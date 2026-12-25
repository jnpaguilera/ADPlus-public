import ADPlus.CodesInAlgebra

/-!
# Calculus of the algebras `IB p X`

* `IB.nbhd`, `IB.of_open`: open subsets of `X` in `OD p` belong to `IB p X`.
* `IB.preimage`: `IB p (ω ^ ω)` is closed under preimages by continuous functions that are definable
from parameters in `OD p`.
* `IsGenericSeq p X G`: `G` is a descending sequence of nonempty subsets of `X` in `OD p` that meets
  every cover of `X` in `OD p`. Such a sequence determines a real `w`, and for every
`W ∈ IB q (ω ^ ω)`, `q ∈ OD p`: `w ∈ W` iff some `G(i)` is contained in `W` (`IsGenericSeq.truth`).
* `IsDegSys.exists_enum_covers`: if `X` is countable then there are countably many such covers.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The elements of `X` that extend the finite sequence `s`. -/
noncomputable def nbhd (X s : M) : M := {x ∈ X ; s ⊆ x}

lemma mem_nbhd_iff {X s x : M} : x ∈ nbhd X s ↔ x ∈ X ∧ s ⊆ x := by simp [nbhd]

instance nbhd.kdefinable {K : Set M} : KFun₂ K (nbhd : M → M → M) := by
  have : KDef₃ K (fun a X s : M => ∀ x, x ∈ a ↔ x ∈ X ∧ s ⊆ x) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_nbhd_iff]
  exact Iff.rfl

instance nbhd.definable : ℒₛₑₜ-function₂[M] nbhd := KDef.definable (K := (∅ : Set M)) inferInstance

namespace IB

variable {p X : M}

lemma nbhd (hX : X ∈ OD p) (hXR : X ⊆ (ω : M) ^ (ω : M)) : ∀ s ∈ finSeq (ω : M),
    nbhd X s ∈ IB p X := by
  have key : ∀ n ∈ (ω : M), ∀ s ∈ (ω : M) ^ n, ADPlus.nbhd X s ∈ IB p X := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro s hs
      have hs0 : s = ∅ := by
        ext z
        refine iff_of_false (fun hz => ?_) not_mem_empty
        obtain ⟨i, hi, -⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hs z hz)
        exact not_mem_empty hi
      have : ADPlus.nbhd X s = X := by
        ext x; rw [mem_nbhd_iff, hs0]
        exact ⟨fun h => h.1, fun h => ⟨h, fun z hz => absurd hz not_mem_empty⟩⟩
      rw [this]; exact whole hX
    · intro n hn ih s hs
      have hsub : n ⊆ succ n := fun x hx => mem_succ_iff.2 (.inr hx)
      have hsn := value_mem hs (mem_succ_self n)
      have hr := restrict_mem_function' hs hsub
      have : ADPlus.nbhd X s = ADPlus.nbhd X (s ↾ n) ∩ basicSet X n (s ‘ n) := by
        ext x
        rw [mem_inter_iff, mem_nbhd_iff, mem_nbhd_iff, mem_basicSet_iff]
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨hx, subset_trans (restrict_subset _ _) h⟩, hx, value_eq (hXR x hx)
              (h _ (kpair_value_mem hs (by simp)))⟩
        · rintro ⟨⟨hx, h₁⟩, -, h₂⟩
          refine ⟨hx, fun z hz => ?_⟩
          obtain ⟨i, hi, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hs z hz)
          rcases mem_succ_iff.1 hi with rfl | hi
          · rw [← value_eq hs hz, ← h₂]; exact kpair_value_mem (hXR x hx) hn
          · exact h₁ _ (kpair_mem_restrict_iff.2 ⟨hz, hi⟩)
      rw [this]; exact inter hX (ih _ hr) (basic hX hn hsn)
  intro s hs
  obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 hs
  exact key n hn s hs

/-- **Open sets.** -/
theorem of_open (hX : X ∈ OD p) (hXR : X ⊆ (ω : M) ^ (ω : M)) {U : M} (hU : U ∈ OD p) (hUX : U ⊆ X)
    (hop : ∀ x ∈ U, ∃ n ∈ (ω : M), ∀ y ∈ X, x ↾ n ⊆ y → y ∈ U) : U ∈ IB p X := by
  obtain ⟨E, hEp, hE⟩ : ∃ E ∈ OD p, ∀ C, C ∈ E ↔ C ∈ ℘ X ∧ C ⊆ U ∧ ∃ s ∈ finSeq (ω : M),
      C = ADPlus.nbhd X s := by
    have hK := OD.isDefClosed p
    have hPX : ℘ X ∈ OD p := by
      have := hK.fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability) (v := ![X])
          (by simpa using hX)
      simpa using this
    refine hK.sep_mem ?_ hPX
    have h₁ : KElem (OD p) X := .of_mem hX
    have h₂ : KElem (OD p) U := .of_mem hU
    clear * - h₁ h₂; kdefinability
  have : U = ⋃ˢ E := by
    ext x
    rw [mem_sUnion_iff]
    constructor
    · intro hx
      obtain ⟨n, hn, h⟩ := hop x hx
      have hxX := hUX x hx
      refine ⟨ADPlus.nbhd X (x ↾ n), (hE _).2 ⟨mem_power_iff.2 fun y hy => (mem_nbhd_iff.1 hy).1,
          fun y hy =>
        h y (mem_nbhd_iff.1 hy).1 (mem_nbhd_iff.1 hy).2, _, restrict_mem_finSeq (hXR x hxX) hn,
            rfl⟩,
        mem_nbhd_iff.2 ⟨hxX, restrict_subset _ _⟩⟩
    · rintro ⟨C, hC, hx⟩; exact ((hE C).1 hC).2.1 x hx
  rw [this]
  refine sUnion hX hEp fun C hC => ?_
  obtain ⟨-, -, s, hs, rfl⟩ := (hE C).1 hC
  exact IB.nbhd hX hXR s hs

/-- **Continuous preimages.** -/
theorem preimage {L : M → M} (hL : ContFn L) (hLd : KFun₁ (OD p) L)
    : ∀ C ∈ IB p ((ω : M) ^ (ω : M)),
    ∀ D : M, (∀ x, x ∈ D ↔ x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ C) → D ∈ IB p ((ω : M) ^ (ω : M)) := by
  have hR := reals_mem_OD p
  have hK := OD.isDefClosed p
  have hLd' : ℒₛₑₜ-function₁ L := KDef.definable hLd
  have hsep : ∀ B : M, ∃ A : M, ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ B := fun B =>
    separation_exists _ (fun x => L x ∈ B) (by clear * - hLd'; definability)
  refine induction hR (subset_refl _) (P := fun C => ∀ D : M,
      (∀ x, x ∈ D ↔ x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ C) →
    D ∈ IB p ((ω : M) ^ (ω : M))) (by clear * - hLd'; definability) (fun n hn m hm D hD => ?_)
        (fun C _ ih D hD => ?_)
    fun E hE ih D hD => ?_
  · have hDp : D ∈ OD p := by
      refine hK.mem_of_unique (P := fun D => ∀ x, x ∈ D ↔ x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ (ω : M)
          ^ (ω : M) ∧ (L x) ‘ n = m) ?_
        (fun x => by rw [hD, mem_basicSet_iff]) fun A hA => by ext x; rw [hA, hD, mem_basicSet_iff]
      have h₁ : KElem (OD p) n := .of_mem (ordinal_mem_OD _ (IsOrdinal.nat hn))
      have h₂ : KElem (OD p) m := .of_mem (ordinal_mem_OD _ (IsOrdinal.nat hm))
      clear * - h₁ h₂ hLd; kdefinability
    refine of_open hR (subset_refl _) hDp (fun x hx => ((hD x).1 hx).1) fun x hx => ?_
    obtain ⟨hxR, hx⟩ := (hD x).1 hx
    obtain ⟨k, hk, h⟩ := hL.cont x hxR n hn
    refine ⟨k, hk, fun y hy hxy => (hD y).2 ⟨hy, mem_basicSet_iff.2 ⟨hL.mem y hy, ?_⟩⟩⟩
    rw [h y hy ((subset_iff_restrict (restrict_mem_function hxR hk) hy hk).1 hxy),
        (mem_basicSet_iff.1 hx).2]
  · obtain ⟨A, hA⟩ := hsep C
    have : D = ((ω : M) ^ (ω : M)) \ A := by
      ext x
      rw [hD, mem_sdiff_iff, mem_sdiff_iff, hA]
      exact ⟨fun ⟨hx, _, h⟩ => ⟨hx, fun h' => h h'.2⟩, fun ⟨hx, h⟩ =>
          ⟨hx, hL.mem x hx, fun h' => h ⟨hx, h'⟩⟩⟩
    rw [this]; exact compl hR (ih A hA)
  · obtain ⟨E', hE'p, hE'⟩ : ∃ E' ∈ OD p, ∀ A, A ∈ E' ↔ A ∈ ℘ ((ω : M) ^ (ω : M)) ∧ ∃ B ∈ E, ∀ x,
      x ∈ A ↔
        x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ B := by
      refine hK.sep_mem ?_ (powerReals_mem hK)
      have h₁ : KElem (OD p) E := .of_mem hE
      clear * - h₁ hLd; kdefinability
    have : D = ⋃ˢ E' := by
      ext x
      rw [hD, mem_sUnion_iff, mem_sUnion_iff]
      constructor
      · rintro ⟨hx, B, hB, hxB⟩
        obtain ⟨A, hA⟩ := hsep B
        exact ⟨A, (hE' A).2 ⟨mem_power_iff.2 fun y hy => ((hA y).1 hy).1, B, hB, hA⟩,
            (hA x).2 ⟨hx, hxB⟩⟩
      · rintro ⟨A, hA, hxA⟩
        obtain ⟨-, B, hB, hA⟩ := (hE' A).1 hA
        exact ⟨((hA x).1 hxA).1, B, hB, ((hA x).1 hxA).2⟩
    rw [this]
    refine sUnion hR hE'p fun A hA => ?_
    obtain ⟨-, B, hB, hA⟩ := (hE' A).1 hA
    exact (ih B hB).2 A hA

end IB

/-! ### Generic sequences -/

/-- `G` is a descending sequence of nonempty subsets of `X` in `OD p` that meets every cover of `X`
in `OD p`. -/
structure IsGenericSeq (p X G : M) : Prop where
  /-- the conditions are subsets of `X` -/
  sub : ∀ i ∈ (ω : M), G ‘ i ⊆ X
  /-- the conditions are nonempty -/
  nonempty : ∀ i ∈ (ω : M), G ‘ i ≠ ∅
  /-- the sequence is descending -/
  decr : ∀ i ∈ (ω : M), G ‘ (succ i) ⊆ G ‘ i
  /-- the sequence meets all covers -/
  meets : ∀ E ∈ OD p, (∀ C ∈ E, C ⊆ X ∧ C ∈ OD p) → X ⊆ ⋃ˢ E → ∃ i ∈ (ω : M), ∃ C ∈ E, G ‘ i ⊆ C

namespace IsGenericSeq

variable {p X G : M} (h : IsGenericSeq p X G)

include h

lemma mono : ∀ k ∈ (ω : M), ∀ i ∈ k, G ‘ k ⊆ G ‘ i := by
  have ha := h.decr
  apply naturalNumber_induction
  · clear * -; definability
  · intro i hi; exact absurd hi not_mem_empty
  · intro k hk ih i hi
    rcases mem_succ_iff.1 hi with rfl | hi
    exacts [ha i hk, subset_trans (ha k hk) (ih i hi)]

/-- Two conditions of the sequence have a common element. -/
lemma common {i k : M} (hi : i ∈ (ω : M)) (hk : k ∈ (ω : M)) : ∃ v, v ∈ G ‘ i ∧ v ∈ G ‘ k := by
  have := IsOrdinal.nat hi
  have := IsOrdinal.nat hk
  rcases IsOrdinal.mem_trichotomy (α := i) (β := k) with h' | rfl | h'
  · obtain ⟨v, hv⟩ := ne_empty_iff.1 (h.nonempty k hk); exact ⟨v, h.mono k hk i h' v hv, hv⟩
  · obtain ⟨v, hv⟩ := ne_empty_iff.1 (h.nonempty i hi); exact ⟨v, hv, hv⟩
  · obtain ⟨v, hv⟩ := ne_empty_iff.1 (h.nonempty i hi); exact ⟨v, hv, h.mono i hi k h' v hv⟩

/-- A set in `OD p` or its complement contains a condition. -/
lemma decides (hX : X ∈ OD p) {W : M} (hW : W ∈ OD p) :
    (∃ i ∈ (ω : M), G ‘ i ⊆ W) ∨ ∃ i ∈ (ω : M), ∀ v ∈ G ‘ i, v ∉ W := by
  have hK := OD.isDefClosed p
  obtain ⟨i, hi, C, hC, hGC⟩ := h.meets (doubleton (X ∩ W) (X \ W))
    (hK.doubleton_mem (hK.inter_mem hX hW) (hK.sdiff_mem hX hW)) (fun C hC => by
      rcases mem_doubleton_iff.1 hC with rfl | rfl
      · exact ⟨fun v hv => (mem_inter_iff.1 hv).1, hK.inter_mem hX hW⟩
      · exact ⟨fun v hv => (mem_sdiff_iff.1 hv).1, hK.sdiff_mem hX hW⟩) fun v hv => by
      rw [mem_sUnion_iff]
      by_cases h' : v ∈ W
      · exact ⟨_, mem_doubleton_iff.2 (.inl rfl), mem_inter_iff.2 ⟨hv, h'⟩⟩
      · exact ⟨_, mem_doubleton_iff.2 (.inr rfl), mem_sdiff_iff.2 ⟨hv, h'⟩⟩
  rcases mem_doubleton_iff.1 hC with rfl | rfl
  · exact .inl ⟨i, hi, fun v hv => (mem_inter_iff.1 (hGC v hv)).2⟩
  · exact .inr ⟨i, hi, fun v hv => (mem_sdiff_iff.1 (hGC v hv)).2⟩

/-- **The real determined by the sequence.** -/
theorem exists_real (hX : X ∈ OD p) (hXR : X ⊆ (ω : M) ^ (ω : M)) : ∃ w ∈ (ω : M) ^ (ω : M),
    ∀ n ∈ (ω : M),
    ∃ i ∈ (ω : M), ∀ v ∈ G ‘ i, v ‘ n = w ‘ n := by
  have hK := OD.isDefClosed p
  obtain ⟨w, hw⟩ := separation_exists ((ω : M) ×ˢ (ω : M)) (fun z => ∃ i ∈ (ω : M), ∀ v ∈ G ‘ i,
    v ‘ (kpair.π₁ z) = kpair.π₂ z) (by clear * -; definability)
  have hw' : ∀ n m, ⟨n, m⟩ₖ ∈ w ↔ (n ∈ (ω : M) ∧ m ∈ (ω : M)) ∧ ∃ i ∈ (ω : M), ∀ v ∈ G ‘ i,
      v ‘ n = m := fun n m => by
    rw [hw]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hwf : w ∈ (ω : M) ^ (ω : M) := by
    refine mem_function.intro (fun z hz => ((hw z).1 hz).1) fun n hn => ?_
    obtain ⟨E, hEp, hE⟩ : ∃ E ∈ OD p, ∀ C, C ∈ E ↔ C ∈ ℘ X ∧ ∃ m ∈ (ω : M), C = basicSet X n m := by
      have hPX : ℘ X ∈ OD p := by
        have := hK.fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability) (v := ![X])
            (by simpa using hX)
        simpa using this
      refine hK.sep_mem ?_ hPX
      have h₁ : KElem (OD p) X := .of_mem hX
      have h₂ : KElem (OD p) n := .of_mem (ordinal_mem_OD _ (IsOrdinal.nat hn))
      clear * - h₁ h₂; kdefinability
    obtain ⟨i, hi, C, hC, hGC⟩ := h.meets E hEp (fun C hC => by
      obtain ⟨h₁, m, hm, rfl⟩ := (hE C).1 hC
      exact ⟨mem_power_iff.1 h₁, IB.mem_OD (IB.basic hX hn hm)⟩) fun v hv =>
          mem_sUnion_iff.2 ⟨basicSet X n (v ‘ n),
        (hE _).2 ⟨mem_power_iff.2 fun y hy => (mem_basicSet_iff.1 hy).1, _, value_mem (hXR v hv)
            hn, rfl⟩,
        mem_basicSet_iff.2 ⟨hv, rfl⟩⟩
    obtain ⟨-, m, hm, rfl⟩ := (hE C).1 hC
    refine ⟨m, (hw' _ _).2 ⟨⟨hn, hm⟩, i, hi, fun v hv => (mem_basicSet_iff.1 (hGC v hv)).2⟩,
        fun m' hm' => ?_⟩
    obtain ⟨-, k, hk, hk'⟩ := (hw' _ _).1 hm'
    obtain ⟨v, hv, hv'⟩ := h.common hi hk
    rw [← hk' v hv', (mem_basicSet_iff.1 (hGC v hv)).2]
  exact ⟨w, hwf, fun n hn => ((hw' _ _).1 (kpair_value_mem hwf hn)).2⟩

/-- **The truth lemma.** -/
theorem truth (hX : X ∈ OD p) {q w : M} (hq : q ∈ OD p) (hw : w ∈ (ω : M) ^ (ω : M))
    (hwG : ∀ n ∈ (ω : M), ∃ i ∈ (ω : M), ∀ v ∈ G ‘ i, v ‘ n = w ‘ n) (hXR : X ⊆ (ω : M) ^ (ω : M)) :
    ∀ W ∈ IB q ((ω : M) ^ (ω : M)), (w ∈ W ↔ ∃ i ∈ (ω : M), G ‘ i ⊆ W) := by
  have hK := OD.isDefClosed p
  refine IB.induction (reals_mem_OD q) (subset_refl _) (by clear * -; definability)
      (fun n hn m hm => ?_)
    (fun W hW ih => ?_) fun E hE ih => ?_
  · obtain ⟨i, hi, hiw⟩ := hwG n hn
    rw [mem_basicSet_iff]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨i, hi, fun v hv => mem_basicSet_iff.2 ⟨hXR v (h.sub i hi v hv), hiw v hv⟩⟩
    · rintro ⟨k, hk, hkW⟩
      obtain ⟨v, hv, hv'⟩ := h.common hi hk
      exact ⟨hw, by rw [← hiw v hv, (mem_basicSet_iff.1 (hkW v hv')).2]⟩
  · rw [mem_sdiff_iff, ih]
    constructor
    · rintro ⟨-, hn⟩
      rcases h.decides hX (OD.subset_of_mem hq (IB.mem_OD hW)) with h' | ⟨i, hi, h'⟩
      · exact absurd h' hn
      · exact ⟨i, hi, fun v hv => mem_sdiff_iff.2 ⟨hXR v (h.sub i hi v hv), h' v hv⟩⟩
    · rintro ⟨i, hi, h₁⟩
      refine ⟨hw, ?_⟩
      rintro ⟨k, hk, h₂⟩
      obtain ⟨v, hv, hv'⟩ := h.common hi hk
      exact (mem_sdiff_iff.1 (h₁ v hv)).2 (h₂ v hv')
  · rw [mem_sUnion_iff]
    constructor
    · rintro ⟨C, hC, hwC⟩
      obtain ⟨i, hi, h'⟩ := (ih C hC).2.1 hwC
      exact ⟨i, hi, fun v hv => mem_sUnion_iff.2 ⟨C, hC, h' v hv⟩⟩
    · rintro ⟨i, hi, hiE⟩
      have hEp := OD.subset_of_mem hq hE
      obtain ⟨E', hE'p, hE'⟩ : ∃ E' ∈ OD p, ∀ A, A ∈ E' ↔ A ∈ ℘ X ∧
          (A = X \ ⋃ˢ E ∨ ∃ C ∈ E, A = X ∩ C) := by
        have hPX : ℘ X ∈ OD p := by
          have := hK.fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability) (v := ![X])
              (by simpa using hX)
          simpa using this
        refine hK.sep_mem ?_ hPX
        have h₁ : KElem (OD p) X := .of_mem hX
        have h₂ : KElem (OD p) E := .of_mem hEp
        clear * - h₁ h₂; kdefinability
      obtain ⟨k, hk, A, hA, hkA⟩ := h.meets E' hE'p (fun A hA => by
        obtain ⟨h₁, rfl | ⟨C, hC, rfl⟩⟩ := (hE' A).1 hA
        · exact ⟨mem_power_iff.1 h₁, hK.sdiff_mem hX (hK.sUnion_mem hEp)⟩
        · exact ⟨mem_power_iff.1 h₁, hK.inter_mem hX
            (OD.subset_of_mem hq (IB.mem_OD (ih C hC).1))⟩) fun v hv => by
          rw [mem_sUnion_iff]
          by_cases h' : v ∈ ⋃ˢ E
          · obtain ⟨C, hC, hvC⟩ := mem_sUnion_iff.1 h'
            exact ⟨X ∩ C, (hE' _).2 ⟨mem_power_iff.2 fun y hy => (mem_inter_iff.1 hy).1,
                .inr ⟨C, hC, rfl⟩⟩,
              mem_inter_iff.2 ⟨hv, hvC⟩⟩
          · exact ⟨X \ ⋃ˢ E, (hE' _).2 ⟨mem_power_iff.2 fun y hy => (mem_sdiff_iff.1 hy).1,
              .inl rfl⟩,
              mem_sdiff_iff.2 ⟨hv, h'⟩⟩
      obtain ⟨-, rfl | ⟨C, hC, rfl⟩⟩ := (hE' A).1 hA
      · obtain ⟨v, hv, hv'⟩ := h.common hi hk
        exact absurd (hiE v hv) (mem_sdiff_iff.1 (hkA v hv')).2
      · exact ⟨C, hC, (ih C hC).2.2 ⟨k, hk, fun v hv => (mem_inter_iff.1 (hkA v hv)).2⟩⟩

end IsGenericSeq

/-- `E` is a cover of `X` by subsets of `X` in `OD p`, and `E ∈ OD p`. -/
def IsCover (p X E : M) : Prop := E ∈ OD p ∧ (∀ C ∈ E, C ⊆ X ∧ C ∈ OD p) ∧ X ⊆ ⋃ˢ E

instance IsCover.kdefinable {K : Set M} : KDef₃ K (IsCover : M → M → M → Prop) :=
    by unfold IsCover; kdefinability

instance IsCover.definable : ℒₛₑₜ-relation₃[M] IsCover := KDef.definable (K := (∅ : Set M))
    inferInstance

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

/-- The nonempty subsets in `OD p` of a countable set are countable. -/
lemma exists_enum_conditions (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {p X e : M}
    (he : Enumerates e X) (hX : X ∈ OD p) :
    ∃ P e' : M, (∀ C, C ∈ P ↔ C ⊆ X ∧ C ∈ OD p ∧ C ≠ ∅) ∧ Enumerates e' P := by
  obtain ⟨P, hP⟩ := separation_exists (℘ X) (fun C => C ∈ OD p ∧ C ≠ ∅) (by clear * -; definability)
  have hP' : ∀ C, C ∈ P ↔ C ⊆ X ∧ C ∈ OD p ∧ C ≠ ∅ := fun C => by rw [hP, mem_power_iff]
  obtain ⟨e', he'⟩ := h.exists_enumerates_of_wo hM hAD hDC he (Z := P)
      (fun C hC => ((hP' C).1 hC).1)
    (OD.wo fun C hC => ((hP' C).1 hC).2.1) ⟨X,
        (hP' X).2 ⟨subset_refl _, hX, ne_empty_iff.2 ⟨_, value_mem he.1 zero_mem_ω⟩⟩⟩
  exact ⟨P, e', hP', he'⟩

/-- A countable set in `OD p` has only countably many covers in `OD p`. -/
lemma exists_enum_covers (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {p X e : M}
    (he : Enumerates e X) (hX : X ∈ OD p) :
    ∃ E : M, (∀ n ∈ (ω : M), IsCover p X (E ‘ n)) ∧ ∀ D, IsCover p X D → ∃ n ∈ (ω : M),
        ∀ C ∈ E ‘ n, C ∈ D := by
  have hK := OD.isDefClosed p
  obtain ⟨P, e', hP, he'⟩ := h.exists_enum_conditions hM hAD hDC he hX
  -- covers by nonempty sets
  obtain ⟨Z, hZ⟩ := separation_exists (℘ P) (IsCover p X) (by clear * -; definability)
  have hXP : X ∈ P := (hP X).2 ⟨subset_refl _, hX, ne_empty_iff.2 ⟨_, value_mem he.1 zero_mem_ω⟩⟩
  have hXZ : ({X} : M) ∈ Z := (hZ _).2 ⟨mem_power_iff.2 fun C hC =>
      by rw [mem_singleton_iff.1 hC]; exact hXP,
    hK.singleton_mem hX, fun C hC => by rw [mem_singleton_iff.1 hC]; exact ⟨subset_refl _, hX⟩,
    fun v hv => mem_sUnion_iff.2 ⟨X, by simp, hv⟩⟩
  obtain ⟨E, hE⟩ := h.exists_enumerates_of_wo hM hAD hDC he' (Z := Z)
      (fun C hC => mem_power_iff.1 ((hZ C).1 hC).1)
    (OD.wo (p := p) fun C hC => ((hZ C).1 hC).2.1) ⟨_, hXZ⟩
  refine ⟨E, fun n hn => ((hZ _).1 (value_mem hE.1 hn)).2, fun D hD => ?_⟩
  -- remove the empty set from a cover
  obtain ⟨D', hD'p, hD'⟩ := hK.sep_mem (P := fun C : M => C ≠ ∅) (by kdefinability) hD.1
  have hD'Z : D' ∈ Z := by
    refine (hZ _).2 ⟨mem_power_iff.2 fun C hC => ?_, hD'p, fun C hC => hD.2.1 C ((hD' C).1 hC).1,
        fun v hv => ?_⟩
    · obtain ⟨h₁, h₂⟩ := (hD' C).1 hC
      exact (hP C).2 ⟨(hD.2.1 C h₁).1, (hD.2.1 C h₁).2, h₂⟩
    · obtain ⟨C, hC, hvC⟩ := mem_sUnion_iff.1 (hD.2.2 v hv)
      exact mem_sUnion_iff.2 ⟨C, (hD' C).2 ⟨hC, ne_empty_iff.2 ⟨v, hvC⟩⟩, hvC⟩
  obtain ⟨n, hn, he⟩ := hE.2 D' hD'Z
  exact ⟨n, hn, fun C hC => ((hD' C).1 (he ▸ hC)).1⟩

/-- **Existence of generic sequences with a side condition.** Let `Q` be a property of conditions
such that every condition with `Q` has, for every cover in `OD p`, a smaller condition with `Q` that
is contained in a member of the cover. -/
theorem exists_genericSeq (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {p X e C₀ : M}
    (he : Enumerates e X) (hX : X ∈ OD p)
    (Q : M → Prop) (hQ : ℒₛₑₜ-predicate Q)
    (hstep : ∀ C, C ⊆ X → C ∈ OD p → C ≠ ∅ → Q C → ∀ E, IsCover p X E → ∃ C', C' ⊆ C ∧ C' ∈ OD p ∧
        C' ≠ ∅ ∧ Q C' ∧
      ∃ D ∈ E, C' ⊆ D) (h₁ : C₀ ⊆ X) (h₂ : C₀ ∈ OD p) (h₃ : C₀ ≠ ∅) (h₄ : Q C₀) :
    ∃ G : M, IsGenericSeq p X G ∧ G ‘ 0 = C₀ ∧ ∀ n ∈ (ω : M), G ‘ n ∈ OD p ∧ Q (G ‘ n) := by
  obtain ⟨P, e', hP, he'⟩ := h.exists_enum_conditions hM hAD hDC he hX
  obtain ⟨E, hE, hEc⟩ := h.exists_enum_covers hM hAD hDC he hX
  obtain ⟨P', hP'⟩ := separation_exists P Q hQ
  have hP'' : ∀ C, C ∈ P' ↔ (C ⊆ X ∧ C ∈ OD p ∧ C ≠ ∅) ∧ Q C := fun C => by rw [hP', hP]
  have hPe : ∃ e : M, IsEnum e P' := ⟨e', fun n a b ha hb =>
      (value_eq he'.1 ha).symm.trans (value_eq he'.1 hb),
    fun C hC => by
      obtain ⟨n, hn, rfl⟩ := he'.2 C ((hP' C).1 hC).1
      exact ⟨n, hn, kpair_value_mem he'.1 hn⟩⟩
  obtain ⟨G, hG, hG0, hGs⟩ := exists_generic_sequence hPe ((hP'' C₀).2 ⟨⟨h₁, h₂, h₃⟩, h₄⟩)
      (fun C C' => C' ⊆ C)
    (fun n C' => ∃ D ∈ E ‘ n, C' ⊆ D) (by definability) (by clear * -; definability)
        fun n hn C hC => by
      obtain ⟨⟨hCX, hCp, hC0⟩, hCQ⟩ := (hP'' C).1 hC
      obtain ⟨C', hC'C, hC'p, hC'0, hC'Q, D, hD, hC'D⟩ := hstep C hCX hCp hC0 hCQ _ (hE n hn)
      exact ⟨C', (hP'' C').2 ⟨⟨subset_trans hC'C hCX, hC'p, hC'0⟩, hC'Q⟩, hC'C, D, hD, hC'D⟩
  have hGv : ∀ n ∈ (ω : M), (G ‘ n ⊆ X ∧ G ‘ n ∈ OD p ∧ G ‘ n ≠ ∅) ∧ Q (G ‘ n) := fun n hn =>
    (hP'' _).1 (value_mem hG hn)
  refine ⟨G, ⟨fun n hn => (hGv n hn).1.1, fun n hn => (hGv n hn).1.2.2, fun n hn => (hGs n hn).1,
      fun D hDp hD hXD => ?_⟩,
    hG0, fun n hn => ⟨(hGv n hn).1.2.1, (hGv n hn).2⟩⟩
  obtain ⟨n, hn, hnD⟩ := hEc D ⟨hDp, hD, hXD⟩
  obtain ⟨C, hC, hGC⟩ := (hGs n hn).2
  exact ⟨_, ω_succ_closed hn, C, hnD C hC, hGC⟩

end IsDegSys

end ADPlus
