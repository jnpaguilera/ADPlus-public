import ADPlus.AlgebraCalculus

/-!
# Projections

`ADReal.proj_mem_IB`: if `W ∈ IB q (ω ^ ω)` then the set of all first coordinates of elements of `W`
belongs to `IB q (ω ^ ω)`. This replaces the uniform projection theorem for `∞`-Borel codes (Larson,
*Extensions of the Axiom of Determinacy*, Theorem 10.2), whose proof uses forcing.

*Proof.* For almost all countable sets `s` of reals every `x ∈ s` in the projection has a witness in
`s`. Let `P` be the projection of `W ∩ s` and `P⁺` the smallest member of `IB ⟨q, s⟩ s` that
contains `P` (`IsHull`). If `x ∈ P⁺`, one builds a generic sequence of conditions `C ⊆ W ∩ s` such
that `x` is in the hull of the projection of every `C`. The real `w` it determines is in `W` by the
truth lemma, and its first coordinate is `x`. So the projection of `W` and `P⁺` have the same
elements in `s`, and the gluing lemma applies. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set of first coordinates of elements of `C`. -/
def InProj (j C x : M) : Prop := ∃ v ∈ C, nth j v 0 = x

instance InProj.kdefinable {K : Set M} : KDef₃ K (InProj : M → M → M → Prop) :=
    by unfold InProj; kdefinability

instance InProj.definable : ℒₛₑₜ-relation₃[M] InProj := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- `D` is the smallest member of `IB p X` that contains the first coordinates of `C`. -/
def IsHull (j p X C D : M) : Prop := D ∈ IB p X ∧ (∀ v ∈ C, nth j v 0 ∈ D) ∧
  ∀ D' ∈ ℘ X, D' ∈ IB p X → (∀ v ∈ C, nth j v 0 ∈ D') → D ⊆ D'

instance IsHull.kdefinable {K : Set M} : KDef₅ K (IsHull : M → M → M → M → M → Prop) :=
    by unfold IsHull; kdefinability

/-- `x` is in the hull of the projection of `C`. -/
def InHull (j p X x C : M) : Prop := ∀ D ∈ ℘ X, D ∈ IB p X → (∀ v ∈ C, nth j v 0 ∈ D) → x ∈ D

instance InHull.kdefinable {K : Set M} : KDef₅ K (InHull : M → M → M → M → M → Prop) :=
    by unfold InHull; kdefinability

lemma inHull_definable (j p X x : M) : ℒₛₑₜ-predicate (InHull j p X x) := by
  have h₁ : KElem (Set.univ : Set M) j := .of_mem trivial
  have h₂ : KElem (Set.univ : Set M) p := .of_mem trivial
  have h₃ : KElem (Set.univ : Set M) X := .of_mem trivial
  have h₄ : KElem (Set.univ : Set M) x := .of_mem trivial
  have : KDef₁ (Set.univ : Set M) (InHull j p X x) :=
    KDef₅.comp (P := InHull) (KFun.const h₁) (KFun.const h₂) (KFun.const h₃) (KFun.const h₄)
        (KFun.projection 0)
  exact KDef.definable this

lemma power_mem_OD {p X : M} (hX : X ∈ OD p) : ℘ X ∈ OD p := by
  have := (OD.isDefClosed p).fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability)
      (v := ![X])
    (by simpa using hX)
  simpa using this

/-- Hulls exist. -/
lemma exists_hull {j p X C : M} (hj : j ∈ OD p) (hX : X ∈ OD p) (hC : C ∈ OD p)
    (hCX : ∀ v ∈ C, nth j v 0 ∈ X) :
    ∃ D, IsHull j p X C D := by
  obtain ⟨E, hEp, hE⟩ : ∃ E ∈ OD p, ∀ D, D ∈ E ↔ D ∈ ℘ X ∧ D ∈ IB p X ∧ ∀ v ∈ C, nth j v 0 ∉ D := by
    refine (OD.isDefClosed p).sep_mem ?_ (power_mem_OD hX)
    have h₁ : KElem (OD p) j := .of_mem hj
    have h₂ : KElem (OD p) X := .of_mem hX
    have h₃ : KElem (OD p) C := .of_mem hC
    have h₄ : KElem (OD p) p := .of_mem (self_mem_OD p)
    clear * - h₁ h₂ h₃ h₄; kdefinability
  have hU := IB.sUnion hX hEp fun D hD => ((hE D).1 hD).2.1
  refine ⟨X \ ⋃ˢ E, IB.compl hX hU, fun v hv => mem_sdiff_iff.2 ⟨hCX v hv, fun h => ?_⟩,
      fun D' _ hD' hD'C x hx => ?_⟩
  · obtain ⟨D, hD, hvD⟩ := mem_sUnion_iff.1 h
    exact ((hE D).1 hD).2.2 v hv hvD
  · obtain ⟨hxX, hxE⟩ := mem_sdiff_iff.1 hx
    by_contra hxD
    exact hxE (mem_sUnion_iff.2 ⟨X \ D', (hE _).2 ⟨mem_power_iff.2 fun y hy =>
        (mem_sdiff_iff.1 hy).1, IB.compl hX hD',
      fun v hv h' => (mem_sdiff_iff.1 h').2 (hD'C v hv)⟩, mem_sdiff_iff.2 ⟨hxX, hxD⟩⟩)

/-- **The density argument.** If `x` is in the hull of the projection of `C`, and `E` is a cover,
then `x` is in the hull of the projection of `C ∩ F` for some `F ∈ E`. -/
lemma InHull.step {j p X x C E : M} (hj : j ∈ OD p) (hX : X ∈ OD p) (hXn : ∀ v ∈ X, nth j v 0 ∈ X)
    (hC : C ∈ OD p)
    (hCX : C ⊆ X) (h : InHull j p X x C) (hE : IsCover p X E) : ∃ B ∈ E, InHull j p X x (C ∩ B) :=
        by
  by_contra! hcon
  have hK := OD.isDefClosed p
  obtain ⟨E', hE'p, hE'⟩ : ∃ E' ∈ OD p, ∀ D, D ∈ E' ↔ D ∈ ℘ X ∧ ∃ B ∈ E, IsHull j p X (C ∩ B) D :=
      by
    refine hK.sep_mem ?_ (power_mem_OD hX)
    have h₁ : KElem (OD p) j := .of_mem hj
    have h₂ : KElem (OD p) X := .of_mem hX
    have h₃ : KElem (OD p) C := .of_mem hC
    have h₄ : KElem (OD p) p := .of_mem (self_mem_OD p)
    have h₅ : KElem (OD p) E := .of_mem hE.1
    clear * - h₁ h₂ h₃ h₄ h₅; kdefinability
  have hU := IB.sUnion hX hE'p fun D hD => by
    obtain ⟨-, B, -, hB⟩ := (hE' D).1 hD; exact hB.1
  have hx := h _ (mem_power_iff.2 (IB.sub hU)) hU fun v hv => by
    obtain ⟨B, hB, hvB⟩ := mem_sUnion_iff.1 (hE.2.2 v (hCX v hv))
    obtain ⟨D, hD⟩ := exists_hull hj hX (hK.inter_mem hC (hE.2.1 B hB).2) fun v hv =>
        hXn v (hCX v (mem_inter_iff.1 hv).1)
    exact mem_sUnion_iff.2 ⟨D, (hE' D).2 ⟨mem_power_iff.2 (IB.sub hD.1), B, hB, hD⟩,
        hD.2.1 v (mem_inter_iff.2 ⟨hv, hvB⟩)⟩
  obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.1 hx
  obtain ⟨-, B, hB, hBD⟩ := (hE' D).1 hD
  exact hcon B hB fun D' hD'X hD' hD'C => hBD.2.2 D' hD'X hD' hD'C x hxD

lemma InHull.ne_empty {j p X x C : M} (hX : X ∈ OD p) (h : InHull j p X x C) : C ≠ ∅ := by
  rintro rfl
  exact not_mem_empty (h ∅ (mem_power_iff.2 (empty_subset _)) (IB.empty hX) fun v hv =>
      absurd hv not_mem_empty)

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

/-- A point in the hull of the projection of `W ∩ s` is in the projection of `W`. -/
lemma inProj_of_inHull (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {q s W x : M} (hj : j ∈ OD q)
    (hs : IsCSet j F s)
    (hW : W ∈ IB q ((ω : M) ^ (ω : M))) (hxs : x ∈ s) (hx : InHull j ⟨q, s⟩ₖ s x (W ∩ s))
        : InProj j W x := by
  have hK := OD.isDefClosed (⟨q, s⟩ₖ : M)
  obtain ⟨hqp, hsp⟩ := of_kpair_OD (self_mem_OD (⟨q, s⟩ₖ : M))
  have hjp := OD.subset_of_mem hqp hj
  have hWp := OD.subset_of_mem hqp (IB.mem_OD hW)
  have hsn : ∀ v ∈ s, ADPlus.nth j v 0 ∈ s := fun v hv => h.cset_nth hs hv zero_mem_ω
  obtain ⟨e, he⟩ := hs.enum
  obtain ⟨G, hG, hG0, hGQ⟩ := h.exists_genericSeq hM hAD hDC he hsp (InHull j ⟨q, s⟩ₖ s x)
      (inHull_definable _ _ _ _)
    (fun C hCs hCp _ hCQ E hE => by
      obtain ⟨B, hB, hBQ⟩ := hCQ.step hjp hsp hsn hCp hCs hE
      exact ⟨C ∩ B, fun v hv => (mem_inter_iff.1 hv).1, hK.inter_mem hCp (hE.2.1 B hB).2,
          hBQ.ne_empty hsp, hBQ, B, hB,
        fun v hv => (mem_inter_iff.1 hv).2⟩)
    (fun v hv => (mem_inter_iff.1 hv).2) (hK.inter_mem hWp hsp) (hx.ne_empty hsp) hx
  obtain ⟨w, hw, hwG⟩ := hG.exists_real hsp hs.sub
  refine ⟨w, (hG.truth hsp hqp hw hwG hs.sub W hW).2 ⟨0, zero_mem_ω, fun v hv => ?_⟩, ?_⟩
  · rw [hG0] at hv; exact (mem_inter_iff.1 hv).1
  · -- the digits of the first coordinate
    have hxR := hs.sub x hxs
    refine play_ext ((ContFn.nth h.coding zero_mem_ω).mem w hw) hxR fun n hn => ?_
    have hm : (j ‘ 0) ‘ n ∈ (ω : M) := value_mem (value_mem h.coding.1 zero_mem_ω) hn
    obtain ⟨i, hi, hiw⟩ := hwG _ hm
    have hB := IB.basic hsp hn (value_mem hw hm)
    have := (hGQ i hi).2 _ (mem_power_iff.2 (IB.sub hB)) hB fun v hv => by
      have hvs := hG.sub i hi v hv
      refine mem_basicSet_iff.2 ⟨hsn v hvs, ?_⟩
      rw [nth_digit h.coding (hs.sub v hvs) zero_mem_ω hn, hiw v hv]
    rw [nth_digit h.coding hw zero_mem_ω hn]
    exact (mem_basicSet_iff.1 this).2.symm

end IsDegSys

/-- **Projections of members of `IB q` are in `IB q`.** -/
theorem ADReal.proj_mem_IB (hM : M ⊨ ZF) (hR : ADReal M) {j c F q W E : M} (h : IsDegSys j c F)
    (hj : j ∈ OD q)
    (hF : F ∈ OD q) (hW : W ∈ IB q ((ω : M) ^ (ω : M))) (hE : ∀ x, x ∈ E ↔ InProj j W x) :
    E ∈ IB q ((ω : M) ^ (ω : M)) := by
  have hWR := IB.sub hW
  have hER : E ⊆ (ω : M) ^ (ω : M) := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := (hE x).1 hx
    exact (ContFn.nth h.coding zero_mem_ω).mem v (hWR v hv)
  -- almost all countable sets contain a witness for each of their elements in the projection
  have hall : Alm j F fun s => ∀ x ∈ s, x ∈ E → ∃ v ∈ s, v ∈ W ∧ nth j v 0 = x := by
    refine hR.alm_normal hM h (fun s x => x ∈ E → ∃ v ∈ s, v ∈ W ∧ nth j v 0 = x)
        (by clear * -; definability) fun x hx => ?_
    by_cases hxE : x ∈ E
    · obtain ⟨v, hv, hvx⟩ := (hE x).1 hxE
      exact (IsDegSys.alm_mem (hWR v hv)).mono fun s _ hvs _ => ⟨v, hvs, hv, hvx⟩
    · exact (IsDegSys.alm_mem hx).mono fun s _ _ h' => absurd h' hxE
  refine h.mem_IB_of_alm hM hR hj hF hER (hall.mono fun s hs hsE => ?_)
  obtain ⟨hqp, hsp⟩ := of_kpair_OD (self_mem_OD (⟨q, s⟩ₖ : M))
  have hK := OD.isDefClosed (⟨q, s⟩ₖ : M)
  obtain ⟨D, hD⟩ := exists_hull (OD.subset_of_mem hqp hj) hsp
    (hK.inter_mem (OD.subset_of_mem hqp (IB.mem_OD hW)) hsp) fun v hv =>
        h.cset_nth hs (mem_inter_iff.1 hv).2 zero_mem_ω
  suffices E ∩ s = D by rw [this]; exact hD.1
  ext x
  constructor
  · intro hx
    obtain ⟨hxE, hxs⟩ := mem_inter_iff.1 hx
    obtain ⟨v, hvs, hvW, rfl⟩ := hsE x hxs hxE
    exact hD.2.1 v (mem_inter_iff.2 ⟨hvW, hvs⟩)
  · intro hx
    have hxs := IB.sub hD.1 x hx
    exact mem_inter_iff.2 ⟨(hE x).2 (h.inProj_of_inHull hM (hR.ad hM) (hR.dcReal hM) hj hs hW hxs
      fun D' hD'X hD' hD'C => hD.2.2 D' hD'X hD' hD'C x hx), hxs⟩

end ADPlus
