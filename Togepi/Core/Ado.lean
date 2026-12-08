module

public meta import Lean.Parser.Do

@[expose] public section

namespace Togepi

open Lean Parser Term

syntax (name := ado) "ado " doSeq : term

meta partial def identifiers : Syntax → List Name
  | .ident _ _ name _ => [name.getRoot]
  | .node _ _ args => args.toList.flatMap identifiers
  | _ => []

meta def doElements (sequence : Syntax) : List Syntax :=
  if sequence.getKind == ``doSeqBracketed then sequence[1].getArgs.toList.map (·[0])
  else if sequence.getKind == ``doSeqIndent then sequence[0].getArgs.toList.map (·[0])
  else []

macro_rules
  | `(ado $sequence) => do
    let elements := doElements sequence
    let some final := elements.getLast? | Macro.throwError "empty ado block"
    let result ← match final with
      | `(doElem| pure $value:term) => pure value
      | `(doElem| return $value:term) => pure value
      | _ => Macro.throwErrorAt final "an ado block ends with `pure e` or `return e`"
    let mut binds : Array (TSyntax `ident × Term) := #[]
    let mut outer : Array (TSyntax `ident × Term) := #[]
    let mut inner : Array (TSyntax `ident × Term) := #[]
    let mut bound : List Name := []
    for element in elements.dropLast do
      match element with
      | `(doElem| let $name:ident ← $value:term) =>
        if let some used := (identifiers value).find? bound.contains then
          Macro.throwErrorAt value s!"`{used}` comes from an earlier `←` in this ado block, so it can only be used in the final `pure`"
        binds := binds.push (name, value)
        bound := name.getId :: bound
      | `(doElem| let $name:ident := $value:term) =>
        if (identifiers value).any bound.contains then
          inner := inner.push (name, value)
          bound := name.getId :: bound
        else outer := outer.push (name, value)
      | _ => Macro.throwErrorAt element "an ado block contains only `let x ← e`, `let x := e` and a final `pure e`"
    let body ← inner.foldrM (fun (name, value) (body : Term) => `(let $name := $value; $body)) result
    let combined : Term ← match binds.toList with
      | [] => `(pure $body)
      | (_, firstValue) :: rest => do
        let names := binds.map (·.1)
        let function ← `(fun $names* => $body)
        rest.foldlM (fun (combined : Term) (_, value) => `($combined <*> $value)) (← `($function <$> $firstValue))
    let wrapped : Term ← outer.foldrM (fun (name, value) (body : Term) => `(let $name := $value; $body)) combined
    `(($wrapped : _))

end Togepi
