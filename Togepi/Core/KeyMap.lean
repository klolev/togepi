module

public import Lean.Data.Json
public meta import Lean.Elab.Tactic

@[expose] public section

open Lean (Json ToJson toJson)

namespace Togepi

open Lean Elab Tactic Meta in
elab "unique_keys" : tactic => do
  let keys ← reduce (← instantiateMVars (← getMainTarget)).appArg!
  if let some (_, keys) := keys.listLit? then
    let keys := keys.filterMap fun | .lit (.strVal k) => some k | _ => none
    let duplicates := (keys.filter fun k => keys.count k > 1).eraseDups
    unless duplicates.isEmpty do
      throwError "duplicate keys: {String.intercalate ", " duplicates}"
  try evalTactic (← `(tactic| simp +decide)) catch _ => pure ()
  let remaining ← getGoals
  unless remaining.isEmpty do
    let pairs ← remaining.mapM fun goal => do
      let type ← instantiateMVars (← goal.getType)
      match_expr type with
      | Not eq => match eq.eq? with
        | some (_, a, b) => pure m!"{a} and {b}"
        | none => pure m!"{type}"
      | _ => pure m!"{type}"
    throwError "can't prove these keys are distinct at compile time: {MessageData.joinSep pairs ", "}\nuse literal keys, or pass a proof with (unique := ...)"

structure KeyMap (β : Type) where
  entries : List (String × β)
  unique : (entries.map (·.1)).Nodup

def KeyMap.ofList (pairs : List (String × β)) (unique : (pairs.map (·.1)).Nodup := by unique_keys) : KeyMap β :=
  ⟨pairs, unique⟩

instance : EmptyCollection (KeyMap β) := ⟨⟨[], .nil⟩⟩

syntax keyMapKey := str <|> ("(" term ")")
syntax keyMapEntry := keyMapKey " := " term
syntax (name := keyMapLiteral) "{" sepBy1(keyMapEntry, ", ", ", ", allowTrailingSep) "}" : term

open Lean Elab Term Meta in
elab_rules (kind := keyMapLiteral) : term <= expectedType
  | `({ $[$entries],* }) => do
    let pairs ← entries.mapM fun
      | `(keyMapEntry| $key:str := $value) => `(($key, $value))
      | `(keyMapEntry| ($key) := $value) => `(($key, $value))
      | _ => throwUnsupportedSyntax
    let_expr KeyMap valueType := ← whnfR (← instantiateMVars expectedType)
      | elabTerm (← `(KeyMap.ofList [$pairs,*])) expectedType
    elabTerm (← `(KeyMap.ofList (β := $(← exprToSyntax valueType)) [$pairs,*])) expectedType

def KeyMap.keys (m : KeyMap β) : List String := m.entries.map (·.1)

def KeyMap.append (first second : KeyMap β)
    (unique : ((first.entries ++ second.entries).map (·.1)).Nodup := by unique_keys) : KeyMap β :=
  ⟨first.entries ++ second.entries, unique⟩

theorem KeyMap.keys_filterMap_sublist (entries : List (String × β)) (f : β → Option γ) :
    ((entries.filterMap fun (k, v) => (f v).map (k, ·)).map (·.1)).Sublist (entries.map (·.1)) := by
  induction entries with
  | nil => simp
  | cons entry entries ih => cases h : f entry.2 <;> simp [h, ih.cons, ih.cons_cons]

def KeyMap.filterMap (m : KeyMap β) (f : β → Option γ) : KeyMap γ :=
  ⟨m.entries.filterMap fun (k, v) => (f v).map (k, ·), m.unique.sublist (keys_filterMap_sublist _ f)⟩

def KeyMap.filter (m : KeyMap β) (keep : String → β → Bool) : KeyMap β :=
  ⟨m.entries.filter fun (k, v) => keep k v, m.unique.sublist ((List.filter_sublist).map _)⟩

instance [ToJson β] : ToJson (KeyMap β) where
  toJson m := Json.mkObj <| m.entries.map fun (k, v) => (k, toJson v)

def KeyMap.toJsonWith (m : KeyMap β) (render : β → Json) : Json :=
  if m.entries.isEmpty then .null else Json.mkObj <| m.entries.map fun (k, v) => (k, render v)

def KeyMap.toNamedList [ToJson β] (m : KeyMap β) (key := "name") : Json :=
  toJson <| m.entries.map fun (k, v) => (toJson v).mergeObj (Json.mkObj [(key, toJson k)])

abbrev StringMap := KeyMap String

end Togepi
