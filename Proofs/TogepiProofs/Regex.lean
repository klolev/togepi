import Togepi.Core.Regex
import RegexCorrectness.Spec
import Regex.Data.String

open Regex.Data
open String (Pos)

namespace Togepi.Cel

/-- `e` matches exactly `word`, between the characters `previous` and `next`. -/
inductive Matches : Option Char → List Char → Option Char → Expr → Prop where
  | char {previous next c} : Matches previous [c] next (.char c)
  | classes {previous next c} {classes : Classes} (h : classes.mem c) : Matches previous [c] next (.classes classes)
  | epsilon {previous next} : Matches previous [] next .epsilon
  | anchor {previous next anchor} (h : nullable previous next (.anchor anchor)) : Matches previous [] next (.anchor anchor)
  | group {previous word next tag e} (h : Matches previous word next e) : Matches previous word next (.group tag e)
  | alternateLeft {previous word next first second} (h : Matches previous word next first) :
    Matches previous word next (.alternate first second)
  | alternateRight {previous word next first second} (h : Matches previous word next second) :
    Matches previous word next (.alternate first second)
  | concat {previous word next first second} (u v : List Char) (split : word = u ++ v)
    (h₁ : Matches previous u (v.head?.or next) first) (h₂ : Matches (u.getLast?.or previous) v next second) :
    Matches previous word next (.concat first second)
  | starEpsilon {previous next greedy e} : Matches previous [] next (.star greedy e)
  | starConcat {previous word next greedy e} (u v : List Char) (split : word = u ++ v)
    (h₁ : Matches previous u (v.head?.or next) e) (h₂ : Matches (u.getLast?.or previous) v next (.star greedy e)) :
    Matches previous word next (.star greedy e)

variable {previous next : Option Char} {word w : List Char} {c : Char} {e first second : Expr}

theorem not_matches_empty : ¬ Matches previous word next .empty := by
  intro h; cases h

theorem matches_alternate : Matches previous word next (alternate first second) ↔ Matches previous word next (.alternate first second) := by
  unfold alternate
  split
  · constructor
    · exact .alternateRight
    · intro h; cases h with
      | alternateLeft h => exact absurd h not_matches_empty
      | alternateRight h => exact h
  · constructor
    · exact .alternateLeft
    · intro h; cases h with
      | alternateLeft h => exact h
      | alternateRight h => exact absurd h not_matches_empty
  · rfl

theorem matches_concat : Matches previous word next (concat first second) ↔ Matches previous word next (.concat first second) := by
  unfold concat
  split
  · exact ⟨fun h => absurd h not_matches_empty, fun h => by cases h with | concat _ _ _ h₁ _ => exact absurd h₁ not_matches_empty⟩
  · exact ⟨fun h => absurd h not_matches_empty, fun h => by cases h with | concat _ _ _ _ h₂ => exact absurd h₂ not_matches_empty⟩
  · constructor
    · intro h
      exact .concat [] word rfl .epsilon (by simpa using h)
    · intro h
      cases h with
      | concat u v split h₁ h₂ => cases h₁; simp at split; subst split; simpa using h₂
  · rfl

theorem nullable_iff : nullable previous next e = true ↔ Matches previous [] next e := by
  induction e generalizing previous next with
  | empty => simp [nullable, not_matches_empty]
  | epsilon => simp [nullable]; exact .epsilon
  | anchor anchor => exact ⟨.anchor, fun h => by cases h; assumption⟩
  | char c => simp [nullable]; intro h; cases h
  | classes cs => simp [nullable]; intro h; cases h
  | group tag e ih => exact ⟨fun h => .group (ih.1 h), fun h => by cases h with | group h => exact ih.2 h⟩
  | alternate first second ih₁ ih₂ =>
    simp only [nullable, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact .alternateLeft (ih₁.1 h)
      · exact .alternateRight (ih₂.1 h)
    · intro h; cases h with
      | alternateLeft h => exact .inl (ih₁.2 h)
      | alternateRight h => exact .inr (ih₂.2 h)
  | concat first second ih₁ ih₂ =>
    simp only [nullable, Bool.and_eq_true]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact .concat [] [] rfl (by simpa using ih₁.1 h₁) (by simpa using ih₂.1 h₂)
    · intro h
      cases h with
      | concat u v split h₁ h₂ =>
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 split.symm
        exact ⟨ih₁.2 (by simpa using h₁), ih₂.2 (by simpa using h₂)⟩
  | star greedy e => simp [nullable]; exact .starEpsilon

theorem getLast?_cons_or (c : Char) (u : List Char) (previous : Option Char) :
    (c :: u).getLast?.or previous = u.getLast?.or (some c) := by
  cases u with
  | nil => simp
  | cons d u => simp [List.getLast?_cons]

theorem star_derive {c : Char} {greedy : Bool} {e : Expr}
    (ih : ∀ {previous word next}, Matches previous (c :: word) next e → Matches (some c) word next (derive previous c e)) :
    ∀ {previous w next x}, Matches previous w next x → x = .star greedy e → ∀ word, w = c :: word →
      Matches (some c) word next (derive previous c (.star greedy e)) := by
  intro previous w next x h
  induction h with
  | starEpsilon => intro _ word hw; cases hw
  | starConcat u v split h₁ h₂ _ ih₂ =>
    intro hx word hw
    cases hx
    cases u with
    | nil =>
      simp only [List.nil_append] at split
      simpa using ih₂ rfl word (split ▸ hw)
    | cons d u =>
      simp only [List.cons_append] at split
      rw [hw] at split
      obtain ⟨rfl, rfl⟩ := List.cons.inj split
      simp only [derive]
      rw [getLast?_cons_or] at h₂
      exact matches_concat.2 (.concat u v rfl (ih h₁) h₂)
  | _ => intro hx; cases hx

theorem derive_iff : Matches previous (c :: word) next e ↔ Matches (some c) word next (derive previous c e) := by
  induction e generalizing previous word next with
  | empty => simp [derive, not_matches_empty]
  | epsilon => simp only [derive, iff_false_intro not_matches_empty, iff_false]; intro h; cases h
  | anchor => simp only [derive, iff_false_intro not_matches_empty, iff_false]; intro h; cases h
  | char d =>
    constructor
    · intro h; cases h; simpa [derive] using Matches.epsilon
    · intro h
      by_cases hcd : c = d
      · subst hcd; simp only [derive, beq_self_eq_true, ite_true] at h; cases h; exact .char
      · simp [derive, hcd, not_matches_empty] at h
  | classes cs =>
    constructor
    · intro h; cases h with | classes hm => simpa [derive, hm] using Matches.epsilon
    · intro h
      by_cases hm : cs.mem c
      · simp only [derive, hm, ite_true] at h; cases h; exact .classes hm
      · simp [derive, hm, not_matches_empty] at h
  | group tag e ih =>
    simp only [derive]
    exact ⟨fun h => by cases h with | group h => exact ih.1 h, fun h => .group (ih.2 h)⟩
  | alternate first second ih₁ ih₂ =>
    simp only [derive, matches_alternate]
    constructor
    · intro h; cases h with
      | alternateLeft h => exact .alternateLeft (ih₁.1 h)
      | alternateRight h => exact .alternateRight (ih₂.1 h)
    · intro h; cases h with
      | alternateLeft h => exact .alternateLeft (ih₁.2 h)
      | alternateRight h => exact .alternateRight (ih₂.2 h)
  | concat first second ih₁ ih₂ =>
    simp only [derive]
    constructor
    · intro h
      cases h with
      | concat u v split h₁ h₂ =>
        cases u with
        | nil =>
          simp only [List.nil_append] at split
          subst split
          have hn : nullable previous (some c) first = true := nullable_iff.2 (by simpa using h₁)
          simp only [hn, ite_true, matches_alternate]
          exact .alternateRight (ih₂.1 (by simpa using h₂))
        | cons d u =>
          simp only [List.cons_append, List.cons.injEq] at split
          obtain ⟨rfl, rfl⟩ := split
          rw [getLast?_cons_or] at h₂
          have left := matches_concat.2 (.concat u v rfl (ih₁.1 h₁) h₂)
          split
          · exact matches_alternate.2 (.alternateLeft left)
          · exact left
    · have fromLeft : Matches (some c) word next (concat (derive previous c first) second) →
          Matches previous (c :: word) next (.concat first second) := by
        intro h
        cases matches_concat.1 h with
        | concat u v split h₁ h₂ =>
          exact .concat (c :: u) v (by simp [split]) (ih₁.2 h₁) (by rw [getLast?_cons_or]; exact h₂)
      split
      · rename_i hn
        intro h
        cases matches_alternate.1 h with
        | alternateLeft h => exact fromLeft h
        | alternateRight h =>
          exact .concat [] (c :: word) rfl (by simpa using nullable_iff.1 hn) (by simpa using ih₂.2 h)
      · exact fromLeft
  | star greedy e ih =>
    constructor
    · intro h; exact star_derive ih.1 h rfl word rfl
    · intro h
      simp only [derive] at h
      cases matches_concat.1 h with
      | concat u v split h₁ h₂ =>
        exact .starConcat (c :: u) v (by simp [split]) (ih.2 h₁) (by rw [getLast?_cons_or]; exact h₂)

theorem matchesPrefix_iff : matchesPrefix e previous w = true ↔ ∃ u v, w = u ++ v ∧ Matches previous u v.head? e := by
  induction w generalizing e previous with
  | nil =>
    simp only [matchesPrefix, nullable_iff]
    constructor
    · intro h; exact ⟨[], [], rfl, h⟩
    · rintro ⟨u, v, split, h⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 split.symm
      exact h
  | cons c rest ih =>
    simp only [matchesPrefix, Bool.or_eq_true, ih, nullable_iff]
    constructor
    · rintro (h | ⟨u, v, rfl, h⟩)
      · exact ⟨[], c :: _, rfl, h⟩
      · exact ⟨c :: u, v, rfl, derive_iff.2 h⟩
    · rintro ⟨u, v, split, h⟩
      cases u with
      | nil => simp only [List.nil_append] at split; subst split; exact .inl h
      | cons d u =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, rfl⟩ := split
        exact .inr ⟨u, v, rfl, derive_iff.1 h⟩

theorem search_iff : search e previous w = true ↔
    ∃ before u v, w = before ++ u ++ v ∧ Matches (before.getLast?.or previous) u v.head? e := by
  induction w generalizing previous with
  | nil =>
    simp only [search, matchesPrefix_iff]
    constructor
    · rintro ⟨u, v, split, h⟩; exact ⟨[], u, v, by simp [split], by simpa using h⟩
    · rintro ⟨before, u, v, split, h⟩
      simp only [List.append_assoc, List.nil_eq, List.append_eq_nil_iff] at split
      obtain ⟨rfl, rfl, rfl⟩ := split
      exact ⟨[], [], rfl, by simpa using h⟩
  | cons c rest ih =>
    simp only [search, Bool.or_eq_true, ih, matchesPrefix_iff]
    constructor
    · rintro (⟨u, v, split, h⟩ | ⟨before, u, v, rfl, h⟩)
      · exact ⟨[], u, v, by simp [split], by simpa using h⟩
      · exact ⟨c :: before, u, v, rfl, by rw [getLast?_cons_or]; exact h⟩
    · rintro ⟨before, u, v, split, h⟩
      cases before with
      | nil => exact .inl ⟨u, v, by simpa using split, by simpa using h⟩
      | cons d before =>
        simp only [List.cons_append, List.append_assoc, List.cons.injEq] at split
        obtain ⟨rfl, rfl⟩ := split
        rw [getLast?_cons_or] at h
        exact .inr ⟨before, u, v, by simp, h⟩

theorem isWordChar_eq (c : Char) : Char.isWordChar c = wordCharacter (some c) := rfl

theorem currWord {s : String} {p : s.Pos} {t₁ t₂ : String} (h : p.Splits t₁ t₂) :
    Regex.Data.String.isCurrWord p = wordCharacter t₂.toList.head? := by
  unfold Regex.Data.String.isCurrWord
  split
  · rename_i ne
    obtain ⟨t, rfl⟩ := h.exists_eq_singleton_append ne
    simp [isWordChar_eq]
  · rename_i eq
    simp only [ne_eq, Decidable.not_not] at eq
    simp [(h.eq_endPos_iff).1 eq, wordCharacter]

theorem previousWord {s : String} {p : s.Pos} {t₁ t₂ : String} (h : p.Splits t₁ t₂) :
    Regex.Data.String.isPrevWord p = wordCharacter t₁.toList.getLast? := by
  unfold Regex.Data.String.isPrevWord
  split
  · rename_i ne
    obtain ⟨t, rfl⟩ := h.exists_eq_append_singleton_of_ne_startPos ne
    simp [isWordChar_eq]
  · rename_i eq
    simp only [ne_eq, Decidable.not_not] at eq
    simp [(h.eq_startPos_iff).1 eq, wordCharacter]

theorem anchor_test {s : String} {p : s.Pos} {t₁ t₂ : String} (h : p.Splits t₁ t₂) (anchor : Anchor) :
    anchor.test p = nullable t₁.toList.getLast? t₂.toList.head? (.anchor anchor) := by
  cases anchor with
  | start => rw [Bool.eq_iff_iff]; simp [Anchor.test, nullable, h.eq_startPos_iff]
  | eos => rw [Bool.eq_iff_iff]; simp [Anchor.test, nullable, h.eq_endPos_iff]
  | wordBoundary =>
    simp only [Anchor.test, Regex.Data.String.isAtWordBoundary, nullable, currWord h, previousWord h]
    cases wordCharacter t₁.toList.getLast? <;> cases wordCharacter t₂.toList.head? <;> rfl
  | nonWordBoundary =>
    simp only [Anchor.test, Regex.Data.String.isAtNonWordBoundary, nullable, currWord h, previousWord h]
    cases wordCharacter t₁.toList.getLast? <;> cases wordCharacter t₂.toList.head? <;> rfl

theorem matches_of_captures {s : String} {p p' : s.Pos} {groups : CaptureGroups s} {e : Expr}
    (h : e.Captures p p' groups) : ∀ {t₁ t₂ : String}, p.Splits t₁ t₂ →
      ∃ m t₃, t₂ = m ++ t₃ ∧ p'.Splits (t₁ ++ m) t₃ ∧ Matches t₁.toList.getLast? m.toList t₃.toList.head? e := by
  induction h with
  | char ne eq =>
    intro t₁ t₂ hs
    obtain ⟨t₃, rfl⟩ := hs.exists_eq_singleton_append ne
    subst eq
    exact ⟨_, t₃, rfl, hs.next, by simpa using Matches.char⟩
  | sparse ne mem =>
    intro t₁ t₂ hs
    obtain ⟨t₃, rfl⟩ := hs.exists_eq_singleton_append ne
    exact ⟨_, t₃, rfl, hs.next, by simpa using Matches.classes mem⟩
  | epsilon => intro t₁ t₂ hs; exact ⟨"", t₂, by simp, by simpa using hs, by simpa using Matches.epsilon⟩
  | anchor test =>
    intro t₁ t₂ hs
    exact ⟨"", t₂, by simp, by simpa using hs, by simpa using Matches.anchor (by rw [← anchor_test hs]; exact test)⟩
  | group _ ih =>
    intro t₁ t₂ hs
    obtain ⟨m, t₃, rfl, hs', matched⟩ := ih hs
    exact ⟨m, t₃, rfl, hs', .group matched⟩
  | alternateLeft _ ih =>
    intro t₁ t₂ hs
    obtain ⟨m, t₃, rfl, hs', matched⟩ := ih hs
    exact ⟨m, t₃, rfl, hs', .alternateLeft matched⟩
  | alternateRight _ ih =>
    intro t₁ t₂ hs
    obtain ⟨m, t₃, rfl, hs', matched⟩ := ih hs
    exact ⟨m, t₃, rfl, hs', .alternateRight matched⟩
  | concat _ _ ih₁ ih₂ =>
    intro t₁ t₂ hs
    obtain ⟨m₁, t₃, rfl, hs₁, matched₁⟩ := ih₁ hs
    obtain ⟨m₂, t₄, rfl, hs₂, matched₂⟩ := ih₂ hs₁
    refine ⟨m₁ ++ m₂, t₄, by simp [String.append_assoc], by simpa [String.append_assoc] using hs₂, ?_⟩
    exact .concat m₁.toList m₂.toList (by simp) (by simpa [List.head?_append] using matched₁)
      (by simpa [List.getLast?_append] using matched₂)
  | starEpsilon => intro t₁ t₂ hs; exact ⟨"", t₂, by simp, by simpa using hs, by simpa using Matches.starEpsilon⟩
  | starConcat _ _ ih₁ ih₂ =>
    intro t₁ t₂ hs
    obtain ⟨m₁, t₃, rfl, hs₁, matched₁⟩ := ih₁ hs
    obtain ⟨m₂, t₄, rfl, hs₂, matched₂⟩ := ih₂ hs₁
    refine ⟨m₁ ++ m₂, t₄, by simp [String.append_assoc], by simpa [String.append_assoc] using hs₂, ?_⟩
    exact .starConcat m₁.toList m₂.toList (by simp) (by simpa [List.head?_append] using matched₁)
      (by simpa [List.getLast?_append] using matched₂)

theorem captures_of_matches {previous word next e} (h : Matches previous word next e) :
    ∀ {s : String} {p : s.Pos} {t₁ t₃ : String}, previous = t₁.toList.getLast? → next = t₃.toList.head? →
      p.Splits t₁ (String.ofList word ++ t₃) →
      ∃ (p' : s.Pos) (groups : CaptureGroups s), p'.Splits (t₁ ++ String.ofList word) t₃ ∧ e.Captures p p' groups := by
  induction h with
  | @char _ _ c =>
    intro s p t₁ t₃ _ _ hs
    have hs' : p.Splits t₁ (String.singleton c ++ t₃) := hs.of_eq rfl (by simp)
    exact ⟨_, .empty, hs'.next.of_eq (by simp) rfl, .char _ hs'.next.get_eq_of_singleton⟩
  | @classes _ _ c _ mem =>
    intro s p t₁ t₃ _ _ hs
    have hs' : p.Splits t₁ (String.singleton c ++ t₃) := hs.of_eq rfl (by simp)
    exact ⟨_, .empty, hs'.next.of_eq (by simp) rfl,
      .sparse _ (by rw [hs'.next.get_eq_of_singleton]; exact Classes.mem_mem.2 mem)⟩
  | epsilon => intro s p t₁ t₃ _ _ hs; exact ⟨p, .empty, hs.of_eq (by simp) (by simp), .epsilon⟩
  | anchor hn =>
    intro s p t₁ t₃ hprevious hnext hs
    subst hprevious hnext
    have hs' : p.Splits t₁ t₃ := hs.of_eq rfl (by simp)
    exact ⟨p, .empty, hs.of_eq (by simp) (by simp), .anchor (by rw [anchor_test hs']; exact hn)⟩
  | @group _ _ _ tag _ _ ih =>
    intro s p t₁ t₃ hprevious hnext hs
    obtain ⟨p', groups, hs', captures⟩ := ih hprevious hnext hs
    exact ⟨p', .group tag p p' groups, hs', .group captures⟩
  | alternateLeft _ ih =>
    intro s p t₁ t₃ hprevious hnext hs
    obtain ⟨p', groups, hs', captures⟩ := ih hprevious hnext hs
    exact ⟨p', groups, hs', .alternateLeft captures⟩
  | alternateRight _ ih =>
    intro s p t₁ t₃ hprevious hnext hs
    obtain ⟨p', groups, hs', captures⟩ := ih hprevious hnext hs
    exact ⟨p', groups, hs', .alternateRight captures⟩
  | concat u v split _ _ ih₁ ih₂ =>
    intro s p t₁ t₃ hprevious hnext hs
    subst split
    obtain ⟨p₁, groups₁, hs₁, captures₁⟩ :=
      ih₁ (t₃ := String.ofList v ++ t₃) hprevious (by simp [hnext, List.head?_append]) (hs.of_eq rfl (by simp [String.append_assoc]))
    obtain ⟨p₂, groups₂, hs₂, captures₂⟩ := ih₂ (by simp [hprevious, List.getLast?_append]) hnext hs₁
    exact ⟨p₂, .concat groups₁ groups₂, hs₂.of_eq (by simp [String.append_assoc]) rfl, .concat captures₁ captures₂⟩
  | starEpsilon => intro s p t₁ t₃ _ _ hs; exact ⟨p, .empty, hs.of_eq (by simp) (by simp), .starEpsilon⟩
  | starConcat u v split _ _ ih₁ ih₂ =>
    intro s p t₁ t₃ hprevious hnext hs
    subst split
    obtain ⟨p₁, groups₁, hs₁, captures₁⟩ :=
      ih₁ (t₃ := String.ofList v ++ t₃) hprevious (by simp [hnext, List.head?_append]) (hs.of_eq rfl (by simp [String.append_assoc]))
    obtain ⟨p₂, groups₂, hs₂, captures₂⟩ := ih₂ (by simp [hprevious, List.getLast?_append]) hnext hs₁
    exact ⟨p₂, .concat groups₁ groups₂, hs₂.of_eq (by simp [String.append_assoc]) rfl, .starConcat captures₁ captures₂⟩

theorem search_iff_searchProblem (e : Expr) (s : String) :
    search e none s.toList = true ↔ RegexCorrectness.Spec.SearchProblem e s.startPos := by
  rw [search_iff]
  constructor
  · rintro ⟨before, u, v, split, h⟩
    have start := (String.splits_startPos s).of_eq rfl
      (show s = String.ofList before ++ (String.ofList u ++ String.ofList v) by
        rw [← String.toList_inj]; simp [split])
    have hp := start.splits_rotateRight.of_eq String.empty_append rfl
    obtain ⟨p', groups, _, captures⟩ :=
      captures_of_matches (t₁ := String.ofList before) (t₃ := String.ofList v) h (by simp) (by simp) hp
    exact ⟨_, p', groups, String.Pos.startPos_le _, captures⟩
  · rintro ⟨p, p', groups, _, captures⟩
    obtain ⟨m, t₃, rest, _, matched⟩ := matches_of_captures captures p.splits
    refine ⟨(s.sliceTo p).copy.toList, m.toList, t₃.toList, ?_, by simpa using matched⟩
    have := congrArg String.toList p.splits.eq_append
    rw [rest] at this
    simpa using this

theorem matchesRegex_iff (pattern : Expr) (text : String) :
    matchesRegex pattern text = true ↔ RegexCorrectness.Spec.SearchProblem pattern text.startPos :=
  search_iff_searchProblem pattern text

end Togepi.Cel
