import ADPlus.Sanity
import ADPlus.ToFoundation
import Foundation.FirstOrder.SetTheory.FunctionSet

/-!
# Dictionary between our set-theoretic notions and Foundation's

Let `M` be a model of ZF. The notions of `ADPlus.Internal` used in the main statement and the
operations of the Foundation library, both computed in `M`, are shown to agree. For example
`IsFunc f X Y` holds exactly when `f ∈ Y ^ X`, and `IsOmega w` exactly when `w = ω`. This allows
Foundation's theorems to be used in proofs about our definitions, which remain unchanged.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

lemma mem_iff_mem {x y : M} : x ε y ↔ x ∈ y := Iff.rfl

lemma sub_iff {a b : M} : Sub a b ↔ a ⊆ b := Iff.rfl

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma isEmp_iff {e : M} : IsEmp e ↔ e = ∅ := by
  simp [IsEmp, mem_iff_mem, mem_ext_iff]

lemma isSucc_iff {s n : M} : IsSucc s n ↔ s = succ n := by
  simp [IsSucc, mem_iff_mem, mem_ext_iff, mem_succ_iff, or_comm]

lemma isUPair_iff {u a b : M} : IsUPair u a b ↔ u = {a, b} := by
  simp [IsUPair, mem_iff_mem, mem_ext_iff (x := u)]

lemma isOPair_iff {p a b : M} : IsOPair p a b ↔ p = ⟨a, b⟩ₖ := by
  simp [IsOPair, isUPair_iff, kpair]

lemma app_iff {f x y : M} : App f x y ↔ ⟨x, y⟩ₖ ∈ f := by
  simp [App, isOPair_iff, mem_iff_mem]

lemma isFunc_iff {f X Y : M} : IsFunc f X Y ↔ f ∈ Y ^ X := by
  simp only [IsFunc, app_iff, isOPair_iff, mem_iff_mem, mem_function_iff, subset_def,
    mem_prod_iff]
  refine and_congr_left' (forall₂_congr fun p _ => ?_)
  constructor
  · rintro ⟨x, y, hx, hy, h⟩; exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, y, hx, hy, h⟩

lemma isInductive_iff {w : M} : IsInductive w ↔ SetTheory.IsInductive w := by
  simp [IsInductive, SetTheory.IsInductive, isEmp_iff, isSucc_iff, mem_iff_mem]

lemma isOmega_iff {w : M} : IsOmega w ↔ w = ω := by
  simp only [IsOmega, isInductive_iff, sub_iff]
  constructor
  · rintro ⟨hw, h⟩
    exact subset_antisymm (h _ ω_isInductive) hw.ω_subset
  · rintro rfl
    exact ⟨ω_isInductive, fun v hv => hv.ω_subset⟩

lemma isReals_iff {R : M} : IsReals R ↔ R = (ω : M) ^ (ω : M) := by
  simp [IsReals, isOmega_iff, isFunc_iff, mem_iff_mem, mem_ext_iff (x := R)]

lemma isPlay_iff {p X : M} : IsPlay p X ↔ p ∈ X ^ (ω : M) := by
  simp [IsPlay, isOmega_iff, isFunc_iff]

lemma isRestr_iff {s p n : M} : IsRestr s p n ↔ s = p ↾ n := by
  rw [mem_ext_iff]
  refine forall_congr' fun q => iff_congr Iff.rfl ?_
  simp only [mem_iff_mem, isOPair_iff, mem_restrict_iff]
  exact and_congr_right' (exists_congr fun k => exists_and_left)

/-! ### Finite sequences and strategies -/

/-- `X^{<ω}`: the set of finite sequences of elements of `X`. Their lengths are the natural numbers
of the model. -/
noncomputable def finSeq (X : M) : M := {s ∈ ℘ ((ω : M) ×ˢ X) ; ∃ n ∈ (ω : M), s ∈ X ^ n}

/-- Natural numbers of the model are subsets of its `ω`. -/
lemma subset_omega_of_mem : ∀ n ∈ (ω : M), n ⊆ (ω : M) := by
  apply naturalNumber_induction
  · definability
  · simp [zero_def]
  · intro n hn ih k hk
    rcases mem_succ_iff.1 hk with rfl | hk
    · exact hn
    · exact ih k hk

lemma mem_finSeq_iff {s X : M} : s ∈ finSeq X ↔ ∃ n ∈ (ω : M), s ∈ X ^ n := by
  simp only [finSeq, mem_sep_iff, mem_power_iff, and_iff_right_iff_imp]
  rintro ⟨n, hn, hs⟩
  exact subset_trans (subset_prod_of_mem_function hs)
    (prod_subset_prod_of_subset (subset_omega_of_mem n hn) (subset_refl X))

lemma isStrategy_iff {σ X : M} : IsStrategy σ X ↔ σ ∈ X ^ finSeq X := by
  simp only [IsStrategy, isOmega_iff, isFunc_iff, mem_iff_mem]
  constructor
  · rintro ⟨S, w, rfl, hS, hσ⟩
    have : S = finSeq X := by ext s; rw [hS, mem_finSeq_iff]
    rwa [this] at hσ
  · intro hσ
    exact ⟨finSeq X, ω, rfl, fun s => mem_finSeq_iff, hσ⟩

lemma followsAt_iff {σ p n : M} :
    FollowsAt σ p n ↔ ∃ y, ⟨p ↾ n, y⟩ₖ ∈ σ ∧ ⟨n, y⟩ₖ ∈ p := by
  simp [FollowsAt, isRestr_iff, app_iff]

end ADPlus
