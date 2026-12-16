module

public import Togepi.Process
public import Togepi.Core.Question

@[expose] public section

open Lean (Json)

namespace Togepi

def openssl (args : Array String) (input : String := "") : IO String := do
  let output ← spawn "openssl" args input
  unless output.exitCode == 0 do
    throw <| .userError s!"openssl {args.getD 0 ""} failed: {output.stderr.trimAsciiEnd}"
  return output.stdout

def generatePrivateKey (algorithm : String) (bits : Nat := 4096) : IO String := do
  match algorithm with
  | "" | "rsa" =>
    let key ← openssl #["genrsa", toString bits]
    if key.startsWith "-----BEGIN RSA" then return key else openssl #["rsa", "-traditional"] key
  | "ecdsa" => openssl #["ecparam", "-name", "prime256v1", "-genkey", "-noout"]
  | "ed25519" => openssl #["genpkey", "-algorithm", "ed25519"]
  | algorithm => throw <| .userError s!"togepi can't generate a {algorithm} private key"

def CertificateRequest.extensions (request : CertificateRequest) : Except String String := do
  let alternatives := request.addresses.map ("IP:" ++ ·) ++ request.names.map ("DNS:" ++ ·)
  for name in alternatives do
    unless name.all fun (c : Char) => c.isAlphanum || ".:*-_".contains c do throw s!"{name} can't be a certificate's name"
  return "\n".intercalate <|
    ["[req]", "distinguished_name = subject", "[subject]", "[extensions]", "extendedKeyUsage = serverAuth, clientAuth",
     if request.isAuthority then "basicConstraints = critical, CA:TRUE" else "basicConstraints = critical, CA:FALSE",
     "keyUsage = critical, digitalSignature, keyEncipherment" ++ if request.isAuthority then ", keyCertSign" else "",
     "subjectKeyIdentifier = hash"]
    ++ (if request.authority.isSome then ["authorityKeyIdentifier = keyid"] else [])
    ++ (if alternatives.isEmpty then [] else [s!"subjectAltName = {", ".intercalate alternatives}"]) ++ [""]

def CertificateRequest.subject (request : CertificateRequest) : String :=
  if request.commonName.isEmpty then "/" else
  "/CN=" ++ String.join (request.commonName.toList.map fun c => if "/+\\".contains c then s!"\\{c}" else c.toString)

def CertificateRequest.issue (request : CertificateRequest) : IO (String × String) := do
  if request.days ≤ 0 then throw <| .userError s!"a certificate can't be valid for {request.days} days"
  let extensions ← IO.ofExcept request.extensions
  let key ← match request.key with
    | some key => pure key
    | none => generatePrivateKey "rsa" 2048
  IO.FS.withTempDir fun directory => do
    let file (name : String) := (directory / name).toString
    IO.FS.writeFile (file "config") extensions
    IO.FS.writeFile (file "key") key
    let signingRequest ← openssl #["req", "-new", "-sha256", "-config", file "config", "-key", file "key", "-subj", request.subject]
    IO.FS.writeFile (file "request") signingRequest
    let signer ← match request.authority with
      | none => pure #["-signkey", file "key"]
      | some (certificate, key) => do
        IO.FS.writeFile (file "authority") certificate
        IO.FS.writeFile (file "authority-key") key
        pure #["-CA", file "authority", "-CAkey", file "authority-key"]
    let serial := (← IO.getRandomBytes 15).foldl (fun number byte => number * 256 + byte.toNat) 1
    let certificate ← openssl <| #["x509", "-req", "-sha256", "-in", file "request", "-days", toString request.days,
      "-set_serial", toString serial, "-extfile", file "config", "-extensions", "extensions"] ++ signer
    return (certificate, key)

end Togepi
