import ADPlus.KDefProject
import ADPlus.Theta

/-!
# Descriptions and recursion with parameters

`the P` is the unique element with the property `P`, or `∅` if there is none. If `P` is definable
from parameters in `K`, so is `the P` (`KFun.the`).

`trec F p α` is the value at the ordinal `α` of the function defined by transfinite recursion with
`F p`: it equals `F p f`, where `f` is the function `β ↦ trec F p β` on `α` (`trec_spec`). It is
definable from the same parameters as `F`, uniformly in `p` (`trec_kdefinable`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

section the
variable {M : Type u} [setLang.Structure M] {K : Set M} {k : ℕ}

/-- Fixing arguments of a definable relation: the parameters become elements of `M`. -/
lemma KDef.definable₁ {P : M → M → Prop} (h : KDef₂ K P) (p : M) : ℒₛₑₜ-predicate (P p) := by
  have := h.definable
  exact Language.DefinableRel.comp (P := P) (hP := this) (Language.DefinableFunction.const p)
    (Language.DefinableFunction.projection 0)

lemma KFun₂.definable₁ {F : M → M → M} (h : KFun₂ K F) (p : M) : ℒₛₑₜ-function₁ (F p) := by
  have : ℒₛₑₜ-function₂ F := KDef.definable h
  exact Language.DefinableFunction₂.comp (F := F) (Language.DefinableFunction.const p)
    (Language.DefinableFunction.projection 0)

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
open Classical in
/-- The unique element with the property `P`, or `∅`. -/
noncomputable def the (P : M → Prop) : M := if h : ∃! y, P y then h.choose else ∅

lemma the_eq {P : M → Prop} {y : M} (h : P y) (hu : ∀ z, P z → z = y) : the P = y := by
  have h' : ∃! y, P y := ⟨y, h, hu⟩
  rw [the, dite_eq_left h']; exact hu _ h'.choose_spec.1

lemma the_iff (P : M → Prop) (y : M) : y = the P ↔
    (P y ∧ ∀ z, P z → z = y) ∨ ((¬ ∃ y, P y ∧ ∀ z, P z → z = y) ∧ y = ∅) := by
  by_cases h : ∃! y, P y
  · obtain ⟨x, hx, hu⟩ := h
    rw [the_eq hx hu]
    constructor
    · rintro rfl; exact .inl ⟨hx, hu⟩
    · rintro (⟨hy, -⟩ | ⟨hn, -⟩); exacts [hu y hy, absurd ⟨x, hx, hu⟩ hn]
  · have h' : ¬ ∃ y, P y ∧ ∀ z, P z → z = y := h
    rw [the, dite_eq_right h]
    constructor
    · rintro rfl; exact .inr ⟨h', rfl⟩
    · rintro (hy | ⟨-, hy⟩); exacts [absurd ⟨y, hy⟩ h', hy]

/-- The description operator preserves definability from parameters in `K`. -/
lemma KFun.the {P : (Fin k → M) → M → Prop}
    (h : KDef K fun w : Fin (k + 1) → M => P (w ·.succ) (w 0)) : KFun K fun v => ADPlus.the (P v)
        := by
  have h₂ : KDef K fun w : Fin (k + 2) → M => P (fun i => w i.succ.succ) (w 0) :=
    (h.retraction (0 :> fun i => i.succ.succ)).of_iff fun v => by simp
  have h₃ : KDef K fun w : Fin (k + 3) → M => P (fun i => w i.succ.succ.succ) (w 0) :=
    (h.retraction (0 :> fun i => i.succ.succ.succ)).of_iff fun v => by simp
  have e : ∀ {n : ℕ} (i j : Fin n), KDef K fun w : Fin n → M => w i = w j := fun i j =>
    KDef₂.comp (P := Eq) (KFun.projection i) (KFun.projection j)
  have e0 : KDef K fun w : Fin (k + 1) → M => w 0 = ∅ :=
    KDef₂.comp (P := Eq) (KFun.projection 0) (KFun.const KElem.empty)
  have h₄ : KDef K fun w : Fin (k + 1) → M =>
      ¬ ∃ y, P (w ·.succ) y ∧ ∀ z, P (w ·.succ) z → z = y :=
    .not (.exs (R := fun w y => P (w ·.succ) y ∧ ∀ z, P (w ·.succ) z → z = y) (.and h₂
      (.all (R := fun w z => P (fun i => w i.succ.succ) z → z = w 0) (.imp h₃ (e 0 1)))))
  refine KDef.of_iff (.or (.and h (.all (R := fun w z => P (w ·.succ) z → z = w 0)
    (.imp h₂ (e 0 1)))) (.and h₄ e0)) fun v => ?_
  exact the_iff _ _
end the

section trec
variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M} {k : ℕ}

/-- Transfinite recursion with a parameter `p`: `trec F p α = F p (trec F p ↾ α)` for ordinals `α`,
and `∅` otherwise. No definability is needed for the definition. -/
noncomputable def trec (F : M → M → M) (p α : M) : M :=
  the fun y => IsOrdinal α ∧ ∃ f, IsAttempt (F p) f ∧ lh f = α ∧ y = F p f

lemma isAttempt_kdefinable {F : M → M → M} (hF : KFun₂ K F) :
    KDef₂ K fun p f => IsAttempt (F p) f := by
  unfold IsAttempt; kdefinability

/-- Uniform definability of the recursion: the parameters are the same as for `F`. -/
lemma trec_kdefinable {F : M → M → M} (hF : KFun₂ K F) : KFun₂ K (trec F) := by
  have := isAttempt_kdefinable hF
  exact KFun.the (P := fun v y => IsOrdinal (v 1) ∧ ∃ f, IsAttempt (F (v 0)) f ∧ lh f = v 1 ∧
    y = F (v 0) f) (by kdefinability)

theorem trec_spec {F : M → M → M} {p : M} (hF : ℒₛₑₜ-function₁ (F p)) {α : M} (hα : IsOrdinal α) :
    ∃ f, IsFunction f ∧ domain f = α ∧ (∀ β ∈ α, f ‘ β = trec F p β) ∧ trec F p α = F p f := by
  have huniq : ∀ {α : M}, IsOrdinal α → ∀ {f g}, IsAttempt (F p) f → IsAttempt (F p) g →
      lh f = α → lh g = α → f = g := fun {α} hα {f g} hf hg h h' => by
    have := hf.1.IsFunction
    have := hg.1.IsFunction
    exact IsAttempt.isAttempt_unique (α := IsOrdinal.toOrdinal α) hf hg h h'
  have hval : ∀ {α f : M}, IsOrdinal α → IsAttempt (F p) f → lh f = α → trec F p α = F p f :=
    fun hα hf h => the_eq ⟨hα, _, hf, h, rfl⟩ (by
      rintro z ⟨-, g, hg, hg', rfl⟩; rw [huniq hα hg hf hg' h])
  obtain ⟨f, hf, hfα⟩ := Replacement.attempt_function_exists (F p) hF (IsOrdinal.toOrdinal α)
  change lh f = α at hfα
  have hff := hf.1.IsFunction
  have hdom : domain f = α := hf.1.domain_eq.trans hfα
  refine ⟨f, hff, hdom, fun β hβ => ?_, hval hα hf hfα⟩
  have hβo : IsOrdinal β := .of_mem hβ
  have hβα : β ⊆ α := hα.transitive _ hβ
  -- the restriction of an attempt is the attempt of length `β`
  obtain ⟨g, hg, hgβ⟩ := Replacement.attempt_function_exists (F p) hF (IsOrdinal.toOrdinal β)
  have hr : f ↾ β = g := IsAttempt.isAttempt_restrict_eq_of_le (α := IsOrdinal.toOrdinal α)
    (β := IsOrdinal.toOrdinal β) hβα hf hg hfα hgβ
  rw [hval hβo hg hgβ, ← hr]
  have hmem := (hf.2 β (hfα ▸ hβ) _).2 rfl
  exact value_eq (hff.mem_function) hmem

end trec

end ADPlus
