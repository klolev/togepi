module

public import Lean.Data.Json

@[expose] public section

open Lean (Json)

namespace Togepi.Yaml

def plain (s : String) : Bool :=
  let chars := s.toList
  !["", "~", "null", "true", "false", "yes", "no", "on", "off", "y", "n"].contains s.toLower
    && chars.all (fun c => 0x20 ≤ c.toNat && c.toNat != 0x7f)
    && !"-?:,[]{}#&*!|>'\"%@`0123456789.+ ".contains (chars.headD ' ')
    && chars.getLast? != some ' ' && chars.getLast? != some ':'
    && (s.splitOn ": ").length == 1 && (s.splitOn " #").length == 1

def quote (s : String) : String := (Json.str s).compress

def text (s : String) : String := if plain s then s else quote s

def blockLines? (s : String) : Option (String × List String) :=
  let lines := s.splitOn "\n"
  let firstLine := (lines.find? (!·.isEmpty)).getD ""
  if lines.length < 2 || firstLine.startsWith " "
      || !s.toList.all (fun c => c == '\n' || c == '\t' || (0x20 ≤ c.toNat && c.toNat != 0x7f)) then none
  else if s.endsWith "\n\n" then none
  else if s.endsWith "\n" then some ("|", lines.dropLast)
  else some ("|-", lines)

def scalar : Json → String
  | .null => "null"
  | .bool b => toString b
  | .str s => text s
  | j => j.compress

def indentLine (line : String) : String := if line.isEmpty then line else "  " ++ line

mutual
partial def lines : Json → List String
  | .obj fields => fields.toList.flatMap fun (k, v) => entry (text k ++ ":") v
  | .arr items => items.toList.flatMap fun v => match v, lines v with
    | .obj fields, first :: rest => if fields.isEmpty then ["- {}"] else ("- " ++ first) :: rest.map indentLine
    | .arr items, first :: rest => if items.isEmpty then ["- []"] else ("- " ++ first) :: rest.map indentLine
    | v, _ => entry "-" v
  | j => match entry "" j with
    | first :: rest => String.ofList (first.toList.drop 1) :: rest
    | [] => []

partial def entry (head : String) : Json → List String
  | .obj fields => if fields.isEmpty then [head ++ " {}"] else head :: (lines (.obj fields)).map indentLine
  | .arr items => if items.isEmpty then [head ++ " []"] else head :: (lines (.arr items)).map indentLine
  | .str s => match blockLines? s with
    | some (indicator, body) => (head ++ " " ++ indicator) :: body.map indentLine
    | none => [head ++ " " ++ text s]
  | j => [head ++ " " ++ scalar j]
end

end Yaml

def _root_.Lean.Json.toYaml (j : Json) : String := String.intercalate "\n" (Yaml.lines j) ++ "\n"

def _root_.Lean.Json.toYamlDocuments (documents : List Json) : String :=
  String.intercalate "---\n" (documents.map Json.toYaml)

end Togepi
