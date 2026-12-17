module

public import Togepi.Core.Read
public meta import Lean.Parser.Do

@[expose] public section

namespace Togepi

open Lean Parser Term

def Ado.andThen [Applicative f] (first : f Unit) (rest : f β) : f β := first *> rest

class Defer (effect : outParam (Type → Type)) (m : Type → Type) where
  defer : effect (m Unit) → m Unit

def forEach [Applicative f] (items : List α) (body : α → f Unit) : f Unit :=
  items.foldr (fun item rest => body item *> rest) (pure ())

syntax:arg (name := ado) "ado " doSeq : term

meta partial def identifiers : Syntax → List Name
  | .ident _ _ name _ => [name.getRoot]
  | .node _ _ args => args.toList.flatMap identifiers
  | _ => []

meta def doElements (sequence : Syntax) : List Syntax :=
  if sequence.getKind == ``doSeqBracketed then sequence[1].getArgs.toList.map (·[0])
  else if sequence.getKind == ``doSeqIndent then sequence[0].getArgs.toList.map (·[0])
  else []

meta def controlTerm (element : Syntax) : MacroM (Option Term) := do
  match element with
  | `(doElem| if $c:term then $t else $e) => return some (← `(if $c then ado $t else ado $e))
  | `(doElem| if $c:term then $t) => return some (← `(if $c then ado $t else pure ()))
  | `(doElem| unless $c do $body) => return some (← `(if $c then pure () else ado $body))
  | `(doElem| for $x:ident in $items do $body) => return some (← `(Togepi.forEach $items fun $x => ado $body))
  | _ =>
    unless element.getKind == ``Lean.Parser.Term.doMatch do return none
    let alternatives := element[6][0].getArgs
    let rewritten ← alternatives.mapM fun alternative => do
      return alternative.setArg 3 (← `(ado $(⟨alternative[3]⟩)))
    return some ⟨Syntax.node .none ``Lean.Parser.Term.match
      #[mkAtom "match", element[2], element[3], element[4], mkAtom "with", element[6].setArg 0 (mkNullNode rewritten)]⟩

macro_rules
  | `(ado $sequence) => do
    let elements := doElements sequence
    if elements.isEmpty then Macro.throwError "empty ado block"
    let mut binds : Array (TSyntax `ident × Term) := #[]
    let mut derived : Array (TSyntax `ident × Term) := #[]
    let mut outer : Array (TSyntax `ident × Term) := #[]
    let mut steps : Array Term := #[]
    let mut final : Option Term := none
    let mut used : List Name := []
    for (element, index) in elements.zipIdx do
      let last := index + 1 == elements.length
      let bound := (binds.map (·.1.getId) ++ derived.map (·.1.getId)).toList
      match element with
      | `(doElem| let $name:ident ← $value:term) =>
        if let some dependency := (identifiers value).find? bound.contains then
          Macro.throwErrorAt value s!"`{dependency}` comes from an earlier `←` in this ado block, so it can't decide what is read"
        binds := binds.push (name, value)
      | `(doElem| let $name:ident := $value:term) =>
        if (identifiers value).any bound.contains then derived := derived.push (name, value)
        else outer := outer.push (name, value)
      | `(doElem| return $value:term) | `(doElem| pure $value:term) =>
        unless last do Macro.throwErrorAt element "`return` must be the last line of an ado block"
        final := some value
      | _ =>
        let line ← match ← controlTerm element with
          | some line => pure line
          | none => match element with
            | `(doElem| $line:term) => pure line
            | _ => Macro.throwErrorAt element "an ado block contains lines, `let x ← e`, `let x := e`, `if`, `unless`, `match`, `for` and a final `return e`"
        steps := steps.push line
      used := used ++ (identifiers element).filter bound.contains
    let closure (names : List Name) : List Name := Id.run do
      let mut needed := names
      for (name, value) in derived.reverse do
        if needed.contains name.getId then needed := needed ++ (identifiers value)
      return needed
    let readsFor (term : Term) : MacroM Term := do
      let needed := closure (identifiers term)
      let lets := derived.filter (needed.contains ·.1.getId)
      let reads := binds.filter (needed.contains ·.1.getId)
      let body ← lets.foldrM (fun (name, value) (body : Term) => `(let $name := $value; $body)) term
      match reads.toList with
      | [] => `(pure $body)
      | (_, first) :: rest =>
        let function ← `(fun $(reads.map (·.1))* => $body)
        rest.foldlM (fun (combined : Term) (_, value) => `($combined <*> Togepi.Reads.reads $value)) (← `($function <$> Togepi.Reads.reads $first))
    let usedEverywhere := closure (used ++ (final.map (identifiers ·.raw)).getD [])
    if let some (name, _) := binds.find? (!usedEverywhere.contains ·.1.getId) then
      Macro.throwErrorAt name s!"`{name.getId}` is read but never used"
    let bound := (binds.map (·.1.getId) ++ derived.map (·.1.getId)).toList
    let lines : Array Term ← steps.mapM fun (line : Term) => do
      if (identifiers line).any bound.contains then `(Togepi.Defer.defer $(← readsFor line))
      else pure line
    let ending ← match final with
      | some value => readsFor value
      | none => match lines.back? with
        | some line => pure line
        | none => Macro.throwError "an ado block needs a line or a final `return e`"
    let lines := if final.isSome then lines else lines.pop
    let combined ← lines.foldrM (fun line (rest : Term) => `(Togepi.Ado.andThen $line $rest)) ending
    let wrapped : Term ← outer.foldrM (fun (name, value) (body : Term) => `(let $name := $value; $body)) combined
    return wrapped

end Togepi
