import ADPlus.Continuous
import ADPlus.SetRecursion
import ADPlus.Theta

/-!
# A strictly increasing sequence of Wadge degrees along a map onto an ordinal

Let `π` map the reals onto the ordinal `α`. By recursion on `ξ ≤ α` let `B_ξ` be the diagonal set
(`diag`) of the join of the sets `B_η`, `η < ξ`, where the index `η` is given by a real `z` with
`π(z) = η`. Under `AD` the sets `B_ξ` are strictly increasing in the Wadge order, so that `B_ξ` has
rank at least `ξ`. The sequence is unique, hence definable from `π`, `α` and the codings used.

This is Solovay's method for constructing sets of large Wadge rank.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The join of the sets `f(π(z))` with `π(z) ∈ dom f`. -/
noncomputable def joinSet (j π f : M) : M := {x ∈ (ω : M) ^ (ω : M) ;
  π ‘ (nth j x 0) ∈ domain f ∧ nth j x 1 ∈ f ‘ (π ‘ (nth j x 0))}

lemma mem_joinSet_iff {j π f x : M} : x ∈ joinSet j π f ↔ x ∈ (ω : M) ^ (ω : M) ∧
    π ‘ (nth j x 0) ∈ domain f ∧ nth j x 1 ∈ f ‘ (π ‘ (nth j x 0)) := by
  simp only [joinSet, mem_sep_iff]

instance joinSet_definable : ℒₛₑₜ-function₃[M] joinSet := by
  have : ℒₛₑₜ-relation₄[M] (fun a j π f => ∀ x, x ∈ a ↔ x ∈ (ω : M) ^ (ω : M) ∧
    π ‘ (nth j x 0) ∈ domain f ∧ nth j x 1 ∈ f ‘ (π ‘ (nth j x 0))) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_joinSet_iff]
  exact Iff.rfl

/-- `f` is the sequence of the sets `B_ξ`, for `ξ < α`. -/
def IsJumpSeq (j e π α f : M) : Prop := IsRec (fun g => diag j e (joinSet j π g)) α f

lemma exists_isJumpSeq (j e π : M) {α : M} (hα : IsOrdinal α) : ∃ f : M, IsJumpSeq j e π α f :=
  exists_isRec _ (by definability) hα

lemma IsJumpSeq.unique {j e π α f g : M} (hα : IsOrdinal α) (hf : IsJumpSeq j e π α f)
    (hg : IsJumpSeq j e π α g) : f = g := IsRec.unique hα hf hg

section

variable {j e π α f : M} (hM : M ⊨ ZF) (hAD : AD M) (hj : IsCoding j) (he : IsEnum e (modSet : M))
  (hα : IsOrdinal α) (hf : IsJumpSeq j e π α f)

include hf in
lemma IsJumpSeq.subset {ξ : M} (hξ : ξ ∈ α) : f ‘ ξ ⊆ (ω : M) ^ (ω : M) := by
  rw [hf.2.2 ξ hξ]; exact fun x hx => (mem_diag_iff.1 hx).1

include hM hAD hj he hα hf in
/-- The sequence is strictly increasing in the Wadge order, as far as its indices are values of `π`.
-/
theorem IsJumpSeq.wlt {ξ η : M} (hξ : ξ ∈ α) (hη : η ∈ ξ)
    (hπ : ∃ z ∈ (ω : M) ^ (ω : M), π ‘ z = η) : WLT (f ‘ η) (f ‘ ξ) := by
  obtain ⟨z, hz, rfl⟩ := hπ
  have hsub := hα.transitive _ hξ
  have hd : domain (f ↾ ξ) = ξ := by
    rw [domain_restrict_eq, hf.2.1]
    exact inter_eq_right_of_subset hsub
  have hle : WLE (f ‘ (π ‘ z)) (joinSet j π (f ↾ ξ)) := by
    refine ContFn.wle (L := fun x => rpair j z x) (.rpair hj (.const hz) .id)
        (by clear * -; definability)
      fun x => ?_
    have hv : (f ↾ ξ) ‘ (π ‘ z) = f ‘ (π ‘ z) := by
      have := hf.1
      exact value_restrict' hf.1.mem_function (hf.2.1.symm ▸ hsub) hη
    constructor
    · intro hx
      have hxR := hf.subset (hsub _ hη) x hx
      refine ⟨hxR, mem_joinSet_iff.2 ⟨rpair_mem hj hz hxR, ?_⟩⟩
      rw [nth_rpair₀ hj hz hxR, nth_rpair₁ hj hz hxR, hd, hv]
      exact ⟨hη, hx⟩
    · rintro ⟨hxR, hx⟩
      have := (mem_joinSet_iff.1 hx).2
      rw [nth_rpair₀ hj hz hxR, nth_rpair₁ hj hz hxR, hd, hv] at this
      exact this.2
  have hlt := hAD.wlt_diag hM hj he (C := joinSet j π (f ↾ ξ)) fun x hx => (mem_joinSet_iff.1 hx).1
  rw [show diag j e (joinSet j π (f ↾ ξ)) = f ‘ ξ from (hf.2.2 ξ hξ).symm] at hlt
  exact ⟨hle.trans hlt.1, fun h => hlt.2 (h.trans hle)⟩

end

end ADPlus
