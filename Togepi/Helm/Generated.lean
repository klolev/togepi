module

public import Togepi.Helm.Convert
public import Togepi.Helm.Date
public import Togepi.Helm.Bcrypt
public import Togepi.Core.Base64

@[expose] public section

open Lean (Json)

namespace Togepi.Helm

def placeholder : Value := .text generatedValue

def transforming : List String :=
  ["b64enc", "b64dec", "sha256sum", "sha1sum", "sha512sum", "adler32sum", "trunc", "substr", "upper", "lower", "title", "nospace",
   "replace", "trimSuffix", "trimPrefix", "trimAll"]

def certificates : List String :=
  ["genCA", "genCAWithKey", "genSelfSignedCert", "genSelfSignedCertWithKey", "genSignedCert", "genSignedCertWithKey", "buildCustomCert"]

def generators : List String :=
  ["randAlphaNum", "randAlpha", "randNumeric", "randAscii", "randBytes", "randInt", "shuffle", "uuidv4", "genPrivateKey", "htpasswd",
   "bcrypt", "derivePassword", "encryptAES", "now", "date", "dateInZone", "date_in_zone", "htmlDate", "ago", "unixEpoch"]

def dateChanges : List String := ["dateModify", "date_modify", "mustDateModify"]

def digits : List Char := "0123456789".toList
def letters : List Char := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def random (bytes : Nat) : RenderM Nat := do (← ask (.random bytes)).getNat?

def randomBelow (limit : Nat) : RenderM Nat := return (← random 24) % limit

def randomText (alphabet : List Char) (length : Nat) : RenderM String := do
  let characters := alphabet.toArray
  let mut number ← random (length + 16)
  let mut text := ""
  for _ in [0:length] do
    text := text.push characters[number % characters.size]!
    number := number / characters.size
  return text

def bytesOf (number count : Nat) : ByteArray :=
  ⟨((List.range count).map fun index => (number >>> (8 * index)).toUInt8).toArray⟩

def now : RenderM Int := do (← ask .time).getInt?

def timeOf (value : Value) : RenderM Int := do
  match value, time? value with
  | _, some seconds => return seconds
  | .integer seconds, _ => return seconds
  | _, _ => now

def hashed (password : String) : RenderM Value := do
  if password.utf8ByteSize > 72 then throw "bcrypt takes passwords of at most 72 bytes"
  return .text (bcrypt password (bytesOf (← random 16) 16))

def shuffled (text : String) : RenderM String := do
  let mut characters := text.toList.toArray
  for index in (List.range characters.size).reverse do
    characters := characters.swapIfInBounds index (← randomBelow (index + 1))
  return String.ofList characters.toList

def pairOf (value : Value) : RenderM (String × String) := do
  let .map reference := value | throw s!"expected a certificate, not a {value.type}"
  let fields ← fieldsOf reference
  return (← asText ((fields.get? "Cert").getD .null), ← asText ((fields.get? "Key").getD .null))

def issued (request : CertificateRequest) : RenderM Value := do
  ofJson (← ask (.certificate request))

def generatedOnline (name : String) (arguments : List Value) : RenderM Value := do
  match name, arguments with
  | "lookup", [apiVersion, kind, ns, object] =>
    ofJson (← ask (.lookup (← asText apiVersion) (← asText kind) (← asText ns) (← asText object)))
  | "randAlphaNum", [count] => return .text (← randomText (letters ++ digits) (toInteger count).toNat)
  | "randAlpha", [count] => return .text (← randomText letters (toInteger count).toNat)
  | "randNumeric", [count] => return .text (← randomText digits (toInteger count).toNat)
  | "randAscii", [count] => return .text (← randomText ((List.range 95).map fun index => Char.ofNat (index + 32)) (toInteger count).toNat)
  | "randBytes", [count] =>
    let count := (toInteger count).toNat
    return .text (base64 (bytesOf (← random count) count))
  | "randInt", [first, last] =>
    let (first, last) := (toInteger first, toInteger last)
    if last ≤ first then throw "the maximum must be above the minimum"
    return .integer (first + (← randomBelow (last - first).toNat))
  | "shuffle", [text] => return .text (← shuffled (← asText text))
  | "uuidv4", [] =>
    let number ← random 16
    let digit (index : Nat) := Nat.digitChar <| match index with
      | 12 => 4
      | 16 => 8 + (number >>> 64) % 4
      | _ => (number >>> (4 * index)) % 16
    let part (start stop : Nat) := String.ofList ((List.range' start (stop - start)).map digit)
    return .text s!"{part 0 8}-{part 8 12}-{part 12 16}-{part 16 20}-{part 20 32}"
  | "bcrypt", [password] => hashed (← asText password)
  | "htpasswd", [user, password] =>
    if (← asText user).contains ':' then throw s!"invalid username: {← asText user}"
    return .text s!"{← asText user}:{← asText (← hashed (← asText password))}"
  | "now", [] => return time (← now)
  | "date", [layout, date] => return .text (dateText (← asText layout) (← timeOf date))
  | "dateInZone", [layout, date, zone] | "date_in_zone", [layout, date, zone] =>
    unless ["", "UTC", "Local"].contains (← asText zone) do throw s!"togepi only knows the time zone UTC, not {← asText zone}"
    return .text (dateText (← asText layout) (← timeOf date))
  | "htmlDate", [date] => return .text (dateText "2006-01-02" (← timeOf date))
  | "unixEpoch", [date] => return .text (toString (← timeOf date))
  | "genPrivateKey", [algorithm] => ofJson (← ask (.privateKey (← asText algorithm)))
  | "genCA", [commonName, days] =>
    issued { commonName := ← asText commonName, days := toInteger days, isAuthority := true }
  | "genCAWithKey", [commonName, days, key] =>
    issued { commonName := ← asText commonName, days := toInteger days, isAuthority := true, key := ← asText key }
  | "genSelfSignedCert", [commonName, addresses, names, days] =>
    issued { commonName := ← asText commonName, addresses := ← strings addresses, names := ← strings names, days := toInteger days }
  | "genSelfSignedCertWithKey", [commonName, addresses, names, days, key] =>
    issued { commonName := ← asText commonName, addresses := ← strings addresses, names := ← strings names, days := toInteger days
             key := ← asText key }
  | "genSignedCert", [commonName, addresses, names, days, authority] =>
    issued { commonName := ← asText commonName, addresses := ← strings addresses, names := ← strings names, days := toInteger days
             authority := ← pairOf authority }
  | "genSignedCertWithKey", [commonName, addresses, names, days, authority, key] =>
    issued { commonName := ← asText commonName, addresses := ← strings addresses, names := ← strings names, days := toInteger days
             authority := ← pairOf authority, key := ← asText key }
  | "buildCustomCert", [certificate, key] => object [("Cert", ← decoded certificate), ("Key", ← decoded key)]
  | _, arguments => throw s!"togepi can't generate this yet, for {arguments.length} arguments"
where
  decoded (value : Value) : RenderM Value := do
    let some text := (base64Decode (← asText value)).bind String.fromUTF8? | throw "this isn't base64"
    return .text text

def generatedOffline (name : String) (arguments : List Value) : RenderM (Option Value) := do
  if name == "lookup" then return some (← object [])
  if generators.contains name then return some placeholder
  if certificates.contains name then return some (← object [("Cert", placeholder), ("Key", placeholder)])
  if transforming.contains name && arguments.any generated then return some placeholder
  return none
where
  generated : Value → Bool
    | .text text => text.contains generatedValue
    | _ => false

def dateChanged (name : String) (change date : Value) : RenderM Value := do
  match duration? (← asText change), time? date with
  | some 0, _ => return date
  | some change, some seconds => return time (seconds + change.fdiv 1000000000)
  | some _, none => return .text s!"{← printed date}{← printed change}"
  | none, _ => if name == "mustDateModify" then throw s!"invalid duration {← printed change}" else return date

def generatedFunction (name : String) (arguments : List Value) : RenderM (Option Value) := do
  if let (true, [change, date]) := (dateChanges.contains name, arguments) then return some (← dateChanged name change date)
  if (← read).answers.isNone then generatedOffline name arguments
  else if name == "lookup" || generators.contains name || certificates.contains name then return some (← generatedOnline name arguments)
  else return none

end Togepi.Helm
