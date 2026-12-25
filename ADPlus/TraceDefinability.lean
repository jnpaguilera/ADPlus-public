import ADPlus.CountableUnions

/-!
# Traces that are not definable from the real

Definability, uniformly in the real `x`, of the statements about traces that are used in the proof
of Lemma `cf`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {q j c F : M}

/-- If `y` is reducible to `x`, then `OD⟨q,y⟩ ⊆ OD⟨q,x⟩`. -/
lemma OD_mono_RLe (hF : F ∈ OD q) {x y : M} (h : RLe F y x) : OD (⟨q, y⟩ₖ : M) ⊆ OD ⟨q, x⟩ₖ := by
  obtain ⟨e, he, rfl⟩ := h
  have hK := OD.isDefClosed (⟨q, x⟩ₖ : M)
  obtain ⟨hq, hx⟩ := of_kpair_OD (self_mem_OD (⟨q, x⟩ₖ : M))
  exact OD.subset_of_mem (hK.kpair_mem hq (hK.fun_mem (f := fun v => rev (v 0) (v 1) (v 2))
    (v := ![F, e, x]) (by kdefinability)
    (by simp [Fin.forall_fin_succ, OD.subset_of_mem hq hF, hx, ordinal_mem_OD _ (.nat he)])))

/-- **Cone definability**: a member of `RealOD q` is in `OD⟨q,x⟩` for all `x` in a cone. -/
lemma onCone_mem_OD (hF : F ∈ OD q) {W : M} (hW : W ∈ RealOD q) : OnCone F fun x =>
    W ∈ OD ⟨q, x⟩ₖ := by
  obtain ⟨r, hr, hW⟩ := hW
  exact ⟨r, hr, fun x _ hrx => OD_mono_RLe hF hrx hW⟩

/-- The set of `x` at which the trace of `U` is not in `OD⟨q,x⟩` belongs to `RealOD q`. -/
lemma badSet_mem (hK : IsCutClass (RealOD q)) (hF : F ∈ OD q) {U S : M} (hU : U ∈ RealOD q)
    (hS : ∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧ trace F U x ∉ OD ⟨q, x⟩ₖ) : S ∈ RealOD q := by
  have hF := OD_subset_RealOD q hF
  have hq := OD_subset_RealOD q (self_mem_OD q)
  exact hK.closed.mem_of_unique (P := fun S => ∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧
    trace F U x ∉ OD ⟨q, x⟩ₖ) (by clear * - hF hq hU; kdefinability) hS
      fun S' h' => by ext x; rw [h', hS]

/-- The quantifier over `Q ∈ OD⟨q,x⟩` of `IsPt.not_mem_iff`, for `Q` coded by the second component.
-/
example (hK : IsCutClass (RealOD q)) {e₂ S : M} (hj : j ∈ RealOD q) (he : e₂ ∈ RealOD q)
    (hS : ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧
      subsetOf e₂ ((ω : M) ×ˢ (ω : M)) (nth j w 1) ∈ OD ⟨q, nth j w 0⟩ₖ ∧
      IsQ (subsetOf e₂ ((ω : M) ×ˢ (ω : M)) (nth j w 1))) : S ∈ RealOD q := by
  have hq := OD_subset_RealOD q (self_mem_OD q)
  have h₃ : KDef₁ (RealOD q) (IsQ : M → Prop) := by unfold IsQ; clear * -; kdefinability
  exact hK.closed.mem_of_unique (P := fun S => ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧
    subsetOf e₂ ((ω : M) ×ˢ (ω : M)) (nth j w 1) ∈ OD ⟨q, nth j w 0⟩ₖ ∧
    IsQ (subsetOf e₂ ((ω : M) ×ˢ (ω : M)) (nth j w 1))) (by
      clear * - hj he hq h₃; kdefinability) hS fun S' h' => by ext x; rw [h', hS]

/-- The definability half of `IsPt.cone_Lx`: `φ ↾ lev φ α ∈ RealOD q` puts all `L^β_x`, `β ≤ α`,
into `OD⟨q,x⟩` on a cone. -/
lemma onCone_Lx (hF : F ∈ OD q) {φ α : M} (hα : IsOrdinal α) (hW : φ ↾ (lev φ α) ∈ RealOD q)
    (hφ : IsFunction φ) : OnCone F fun x => ∀ β ∈ succ α, Lx F φ β x ∈ OD ⟨q, x⟩ₖ := by
  obtain ⟨r, hr, h⟩ := onCone_mem_OD hF hW
  refine ⟨r, hr, fun x hx hrx β hβ => ?_⟩
  have hψ := h x hx hrx
  have hK := OD.isDefClosed (⟨q, x⟩ₖ : M)
  obtain ⟨hq, hxK⟩ := of_kpair_OD (self_mem_OD (⟨q, x⟩ₖ : M))
  have hFK := OD.subset_of_mem hq hF
  have hαo := hα.succ
  have hβK := ordinal_mem_OD (⟨q, x⟩ₖ : M) (.of_mem (h := hαo) hβ)
  -- `φ` and its restriction have the same sets `lev` at `β`
  have hsub : lev φ α ⊆ domain φ := fun z hz => (mem_lev_iff.1 hz).1
  have hdom : domain (φ ↾ (lev φ α)) = lev φ α := by
    rw [domain_restrict_eq]; exact inter_eq_right_of_subset hsub
  have hv : ∀ z ∈ lev φ α, (φ ↾ (lev φ α)) ‘ z = φ ‘ z := fun z hz =>
    value_restrict' hφ.mem_function hsub hz
  have hβα : succ β ⊆ succ α := fun γ hγ => by
    rcases mem_succ_iff.1 hγ with rfl | hγ
    exacts [hβ, hαo.transitive _ hβ _ hγ]
  have hlev : ∀ z, z ∈ lev (φ ↾ (lev φ α)) β ↔ z ∈ lev φ β := fun z => by
    rw [mem_lev_iff, hdom]
    constructor
    · rintro ⟨h₁, h₂⟩; rw [hv z h₁] at h₂; exact mem_lev_iff.2 ⟨hsub z h₁, h₂⟩
    · intro h₁
      obtain ⟨h₂, h₃⟩ := mem_lev_iff.1 h₁
      have h₄ := mem_lev_iff.2 ⟨h₂, hβα _ h₃⟩
      exact ⟨h₄, by rwa [hv z h₄]⟩
  have hin : ∀ z, z ∈ lev φ β → z ∈ lev φ α := fun z hz => by
    obtain ⟨h₂, h₃⟩ := mem_lev_iff.1 hz; exact mem_lev_iff.2 ⟨h₂, hβα _ h₃⟩
  have key : ∀ p, p ∈ Lx F φ β x ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      rev F (kpair.π₁ p) x ∈ lev (φ ↾ (lev φ α)) β ∧ rev F (kpair.π₂ p) x ∈ lev (φ ↾ (lev φ α)) β ∧
      (φ ↾ (lev φ α)) ‘ (rev F (kpair.π₁ p) x) ⊆ (φ ↾ (lev φ α)) ‘ (rev F (kpair.π₂ p) x) :=
          fun p => by
    simp only [Lx, mem_sep_iff, hlev]
    refine and_congr_right fun _ => and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
    rw [hv _ (hin _ h₁), hv _ (hin _ h₂)]
  generalize φ ↾ (lev φ α) = ψ at hψ key
  exact hK.mem_of_unique (P := fun y => ∀ p, p ∈ y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    rev F (kpair.π₁ p) x ∈ lev ψ β ∧ rev F (kpair.π₂ p) x ∈ lev ψ β ∧
    ψ ‘ (rev F (kpair.π₁ p) x) ⊆ ψ ‘ (rev F (kpair.π₂ p) x))
    (by clear * - hψ hFK hxK hβK; kdefinability) key fun y h' => by ext p; rw [h', key]

end ADPlus
