import ADPlus.DefinabilityCut
import ADPlus.Localization

/-!
# Dependent choice in `L(S, T, ℝ)`

Part (1) of the localization lemma for a pair of sets of ordinals: if `M` satisfies `DC_ℝ`, then
`L(⟨S, T⟩, ℝ)` satisfies full `DC`. In this model every set is definable from `S`, `T`, a real and
ordinals, so that a choice can be reduced to the choice of a real.

The manuscript uses this in its proof of Lemma `size`. The proof of the main theorem formalized here
does not need it.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

/-- If every member of the transitive closure of `D` is definable from ordinals, a real and one
parameter, and the universe is `L(D, ℝ)`, then `DC_ℝ` implies `DC`. -/
theorem DCReal.dc_of_inLReal {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : DCReal M) {D q : M} (hq : IsCutClass (RealOD q)) (hD : HerK (RealOD q) D)
    (hV : ∀ x : M, InLReal D ((ω : M) ^ (ω : M)) x) : DC M :=
  h.dc_of_RealOD fun x => hq.inLReal_mem hD (hV x)

/-- **`L(S, T, ℝ)` satisfies `DC`**, for sets `S` and `T` of ordinals, if the universe satisfies
`DC_ℝ`. -/
theorem LReal.dc_ordinals {M : Type u} [setLang.Structure M] (hM : M ⊨ ZF) (h : DCReal M)
    {S T D R : M}
    (hR : IsReals R) (hD : IsOPair D S T) (hS : ∀ x, x ε S → IsOrd x) (hT : ∀ x, x ε T → IsOrd x) :
    DC (LReal D R) := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have hN := LReal.models_ZF hM D R
  let D' : LReal D R := ⟨D, inLReal_left D R⟩
  have : Nonempty (LReal D R) := ⟨D'⟩
  have := ToFoundation.models_ZF hN
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  obtain rfl := isReals_iff.1 hR
  obtain rfl := isOPair_iff.1 hD
  have hreal : ∀ x ∈ (ω : M) ^ (ω : M), InLReal ⟨S, T⟩ₖ ((ω : M) ^ (ω : M)) x := fun x hx =>
    (inLReal_right _ _).of_mem hx
  have hRv : ((ω : LReal ⟨S, T⟩ₖ ((ω : M) ^ (ω : M))) ^ (ω : LReal ⟨S, T⟩ₖ ((ω : M) ^ (ω : M)))) =
      ⟨(ω : M) ^ (ω : M), inLReal_right _ _⟩ := Inner.ext (Inner.val_reals hreal)
  -- `S` and `T` belong to the inner model
  have hST := Inner.of_kpair D'.property
  let S' : LReal ⟨S, T⟩ₖ ((ω : M) ^ (ω : M)) := ⟨S, hST.1⟩
  let T' : LReal ⟨S, T⟩ₖ ((ω : M) ^ (ω : M)) := ⟨T, hST.2⟩
  have hD' : D' = ⟨S', T'⟩ₖ := Inner.ext (by simp [D', S', T'])
  obtain ⟨q, hq, hc⟩ := exists_isCutClass D'
  rw [hD'] at hq
  obtain ⟨hSq, hTq⟩ := of_kpair_OD hq
  have hord : ∀ X : LReal ⟨S, T⟩ₖ ((ω : M) ^ (ω : M)), (∀ x, x ε X.val → IsOrd x) → X ∈ OD q →
      HerK (RealOD q) X := fun X hX hXq => .of_forall_mem (OD_subset_RealOD q hXq) fun x hx =>
    hc.herK_ordinal (Inner.isOrdinal_val_iff.1 (isOrd_iff.1 (hX x.val (Inner.mem_iff.1 hx))))
  refine DCReal.dc_of_inLReal (h.inner hM hN fun x R' hR' hx => ?_) (D := D') hc ?_ fun x => ?_
  · obtain rfl := isReals_iff.1 hR'
    exact hreal x hx
  · rw [hD']
    exact hc.herK_kpair (hord S' hS hSq) (hord T' hT hTq)
  · rw [hRv]; exact LReal.inLReal hM _ _ x

end ADPlus
