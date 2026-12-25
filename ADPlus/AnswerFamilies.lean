import ADPlus.ForcedAnswers

/-!
# Every member of the algebra is decided

`exists_ansDec`: for every `W ∈ IB q (ω ^ ω)` there are two families that decide `ans c j u y ∈ W`
for all `u` and all `u`-generic `y`. The proof is by induction on `W`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section
variable {q c j : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hj : IsCoding j)

/-- Extending an initial segment of `y`. -/
lemma sub_restrict {X s y k : M} (hs : s ∈ finSeq X) (hsy : s ⊆ y)
    (h : domain s ⊆ k) : s ⊆ y ↾ k := fun z hz => by
  obtain ⟨hd, hsd⟩ := fs_dom hs
  obtain ⟨i, hi, v, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hsd z hz)
  exact kpair_mem_restrict_iff.2 ⟨hsy _ hz, h i hi⟩

/-- The families of the basic step: `P` is the condition on the `n`-th digit of the answer. -/
lemma exists_fam_digit (hcq : c ∈ OD q) (hjq : j ∈ OD q) {n : M} (hn : n ∈ (ω : M)) (P : M → Prop)
    (hP : KDef₁ (OD q) P) : ∃ V, IsFam q V ∧ ∀ s ∈ finSeq (ω : M), ∀ u, u ∈ V ‘ s ↔
      u ∈ (ω : M) ^ (ω : M) ∧ ∃ k ∈ (ω : M), ∀ u' ∈ (ω : M) ^ (ω : M), u' ↾ k = u ↾ k →
        ∀ y ∈ (ω : M) ^ (ω : M), s ⊆ y → P ((ans c j u' y) ‘ n) := by
  obtain ⟨V, hV, hVm⟩ := OD.exists_family (OD.seqs q) (reals_mem_OD q)
    (fun u s => ∃ k ∈ (ω : M), ∀ u' ∈ (ω : M) ^ (ω : M), u' ↾ k = u ↾ k →
        ∀ y ∈ (ω : M) ^ (ω : M), s ⊆ y → P ((ans c j u' y) ‘ n)) (by
      have h₁ : KElem (OD q) c := .of_mem hcq
      have h₂ : KElem (OD q) j := .of_mem hjq
      have h₃ : KElem (OD q) n := .of_mem (OD.nat hn)
      clear * - h₁ h₂ h₃ hP; kdefinability)
  refine ⟨V, ⟨hV, fun s hs => ?_⟩, hVm⟩
  have hsV : V ‘ s ∈ OD q := OD.fun₂ value inferInstance hV (OD.seq hs)
  refine IB.of_open (reals_mem_OD q) (subset_refl _) hsV (fun u hu => ((hVm s hs u).1 hu).1)
    fun u hu => ?_
  obtain ⟨huR, k, hk, h⟩ := (hVm s hs u).1 hu
  refine ⟨k, hk, fun v hv huv => (hVm s hs v).2 ⟨hv, k, hk, fun u' hu' e => h u' hu' ?_⟩⟩
  rw [e, (subset_iff_restrict (restrict_mem_function huR hk) hv hk).1 huv]

include hc hj

lemma exists_ansDec_basic (hcq : c ∈ OD q) (hjq : j ∈ OD q) {n m : M} (hn : n ∈ (ω : M))
    (hm : m ∈ (ω : M)) : ∃ G ∈ OD q, AnsDec q c j (basicSet ((ω : M) ^ (ω : M)) n m) G := by
  have hkm : KElem (OD q) m := .of_mem (OD.nat hm)
  obtain ⟨V, hV, hVm⟩ := exists_fam_digit hcq hjq hn (fun i => i = m)
    (by clear * - hkm; kdefinability)
  obtain ⟨V', hV', hVm'⟩ := exists_fam_digit hcq hjq hn (fun i => i ≠ m)
    (by clear * - hkm; kdefinability)
  refine ⟨⟨V, V'⟩ₖ, (OD.isDefClosed q).kpair_mem hV.1 hV'.1, ansDec_iff.2 ?_⟩
  rw [kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨⟨⟨hV, hV'⟩, fun s hs t ht hst u hu => ?_, fun s hs t ht hst u hu => ?_⟩,
    fun u hu s hs => ?_, fun u hu y hy k hk h => ?_, fun u hu y hy k hk h => ?_⟩
  · obtain ⟨huR, k, hk, h⟩ := (hVm s hs u).1 hu
    exact (hVm t ht u).2 ⟨huR, k, hk, fun u' hu' e y hy hty =>
      h u' hu' e y hy (subset_trans hst hty)⟩
  · obtain ⟨huR, k, hk, h⟩ := (hVm' s hs u).1 hu
    exact (hVm' t ht u).2 ⟨huR, k, hk, fun u' hu' e y hy hty =>
      h u' hu' e y hy (subset_trans hst hty)⟩
  · obtain ⟨y, hy, hsy⟩ := exists_real_above hs
    obtain ⟨k, hk, h⟩ := ans_cont hc hj hu hy hn
    obtain ⟨l, hl, h₁, h₂⟩ := exists_nat_max hk (fs_dom hs).1
    have ht := restrict_mem_finSeq hy hl
    have hkey : ∀ u' ∈ (ω : M) ^ (ω : M), u' ↾ k = u ↾ k → ∀ y' ∈ (ω : M) ^ (ω : M), y ↾ l ⊆ y' →
        (ans c j u' y') ‘ n = (ans c j u y) ‘ n := fun u' hu' e y' hy' hyy' =>
      h u' hu' y' hy' e (restrict_of_subset
        ((subset_iff_restrict (restrict_mem_function hy hl) hy' hl).1 hyy') h₁)
    refine ⟨_, ht, sub_restrict hs hsy h₂, ?_⟩
    by_cases hd : (ans c j u y) ‘ n = m
    · exact .inl ((hVm _ ht u).2 ⟨hu, k, hk, fun u' hu' e y' hy' hyy' =>
        (hkey u' hu' e y' hy' hyy').trans hd⟩)
    · exact .inr ((hVm' _ ht u).2 ⟨hu, k, hk, fun u' hu' e y' hy' hyy' he =>
        hd ((hkey u' hu' e y' hy' hyy').symm.trans he)⟩)
  · obtain ⟨-, l, hl, h'⟩ := (hVm _ (restrict_mem_finSeq hy.1 hk) u).1 h
    exact mem_basicSet_iff.2 ⟨ans_mem hc hj hu hy.1, h' u hu rfl y hy.1 (restrict_subset _ _)⟩
  · obtain ⟨-, l, hl, h'⟩ := (hVm' _ (restrict_mem_finSeq hy.1 hk) u).1 h
    exact fun hW => h' u hu rfl y hy.1 (restrict_subset _ _) (mem_basicSet_iff.1 hW).2

lemma AnsDec.compl {W G : M} (h : AnsDec q c j W G) :
    AnsDec q c j (((ω : M) ^ (ω : M)) \ W) ⟨kpair.π₂ G, kpair.π₁ G⟩ₖ := by
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆, h₇⟩ := ansDec_iff.1 h
  refine ansDec_iff.2 ?_
  rw [kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨⟨⟨h₂, h₁⟩, h₄, h₃⟩, fun u hu s hs => ?_, fun u hu y hy k hk h => ?_,
    fun u hu y hy k hk h h' => ?_⟩
  · obtain ⟨t, ht, hst, h⟩ := h₅ u hu s hs; exact ⟨t, ht, hst, h.symm⟩
  · exact mem_sdiff_iff.2 ⟨ans_mem hc hj hu hy.1, h₇ u hu y hy k hk h⟩
  · exact (mem_sdiff_iff.1 h').2 (h₆ u hu y hy k hk h)

omit hc hj in
/-- The union step. -/
lemma exists_ansDec_sUnion (hcq : c ∈ OD q) (hjq : j ∈ OD q) {E : M} (hE : E ∈ OD q)
    (h : ∀ C ∈ E, ∃ G ∈ OD q, AnsDec q c j C G) : ∃ G ∈ OD q, AnsDec q c j (⋃ˢ E) G := by
  have hR := reals_mem_OD q
  obtain ⟨f, hf, hfs⟩ := OD.choice hE (AnsDec q c j)
    (AnsDec.kdef (.of_mem (self_mem_OD q)) (.of_mem hcq) (.of_mem hjq)) h
  have hkf : KElem (OD q) f := .of_mem hf
  have hkE : KElem (OD q) E := .of_mem hE
  obtain ⟨V, hV, hVm⟩ := OD.exists_family (OD.seqs q) hR
    (fun u s => ∃ C ∈ E, u ∈ (kpair.π₁ (f ‘ C)) ‘ s) (by clear * - hkf hkE; kdefinability)
  have hkV : KElem (OD q) V := .of_mem hV
  obtain ⟨V', hV', hVm'⟩ := OD.exists_family (OD.seqs q) hR
    (fun u s => ∀ t ∈ finSeq (ω : M), s ⊆ t → u ∉ V ‘ t) (by clear * - hkV; kdefinability)
  have hVI : ∀ s ∈ finSeq (ω : M), V ‘ s ∈ IB q ((ω : M) ^ (ω : M)) := fun s hs => by
    have hks : KElem (OD q) s := .of_mem (OD.seq hs)
    obtain ⟨A, hA, hAv, -⟩ := (OD.isDefClosed q).exists_graph_mem hE
      (fun C => (kpair.π₁ (f ‘ C)) ‘ s) (by clear * - hkf hks; kdefinability)
    refine IB.iUnion hR hE hA (fun C hC => by rw [hAv C hC]; exact (hfs C hC).2.fam₁.2 s hs)
      fun u => ?_
    rw [hVm s hs u]
    constructor
    · rintro ⟨-, C, hC, h⟩; exact ⟨C, hC, by rwa [hAv C hC]⟩
    · rintro ⟨C, hC, h⟩
      rw [hAv C hC] at h
      exact ⟨IB.sub ((hfs C hC).2.fam₁.2 s hs) u h, C, hC, h⟩
  have hmono : MonoFam V := fun s hs t ht hst u hu => by
    obtain ⟨huR, C, hC, h⟩ := (hVm s hs u).1 hu
    exact (hVm t ht u).2 ⟨huR, C, hC, (hfs C hC).2.mono₁ s hs t ht hst u h⟩
  have hVI' : ∀ s ∈ finSeq (ω : M), V' ‘ s ∈ IB q ((ω : M) ^ (ω : M)) := fun s hs => by
    have hks : KElem (OD q) s := .of_mem (OD.seq hs)
    obtain ⟨I, hI, hIm⟩ := (OD.isDefClosed q).sep_mem (A := finSeq (ω : M)) (P := fun t => s ⊆ t)
      (by clear * - hks; kdefinability) (OD.seqs q)
    obtain ⟨D, hD⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun u => ∃ t ∈ I, u ∈ V ‘ t)
      (by clear * -; definability)
    have hDI : D ∈ IB q ((ω : M) ^ (ω : M)) := IB.iUnion hR hI hV
      (fun t ht => hVI t ((hIm t).1 ht).1) fun u => (hD u).trans
        (and_iff_right_of_imp fun ⟨t, ht, h⟩ => ((hVm t ((hIm t).1 ht).1 u).1 h).1)
    have : V' ‘ s = ((ω : M) ^ (ω : M)) \ D := by
      ext u
      rw [hVm' s hs u, mem_sdiff_iff, hD]
      refine and_congr_right fun hu => ⟨fun h ⟨_, t, ht, h'⟩ => ?_, fun h t ht hst h' => ?_⟩
      · exact h t ((hIm t).1 ht).1 ((hIm t).1 ht).2 h'
      · exact h ⟨hu, t, (hIm t).2 ⟨ht, hst⟩, h'⟩
    rw [this]; exact IB.compl hR hDI
  refine ⟨⟨V, V'⟩ₖ, (OD.isDefClosed q).kpair_mem hV hV', ansDec_iff.2 ?_⟩
  rw [kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨⟨⟨⟨hV, hVI⟩, hV', hVI'⟩, hmono, fun s hs t ht hst u hu => ?_⟩, fun u hu s hs => ?_,
    fun u hu y hy k hk h => ?_, fun u hu y hy k hk h h' => ?_⟩
  · obtain ⟨huR, h⟩ := (hVm' s hs u).1 hu
    exact (hVm' t ht u).2 ⟨huR, fun r hr htr => h r hr (subset_trans hst htr)⟩
  · by_cases hex : ∃ t ∈ finSeq (ω : M), s ⊆ t ∧ u ∈ V ‘ t
    · obtain ⟨t, ht, hst, h⟩ := hex; exact ⟨t, ht, hst, .inl h⟩
    · exact ⟨s, hs, subset_refl _, .inr ((hVm' s hs u).2 ⟨hu, fun t ht hst h =>
        hex ⟨t, ht, hst, h⟩⟩)⟩
  · obtain ⟨-, C, hC, h⟩ := (hVm _ (restrict_mem_finSeq hy.1 hk) u).1 h
    exact mem_sUnion_iff.2 ⟨C, hC, (hfs C hC).2.sound₁ u hu y hy k hk h⟩
  · obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.1 h'
    have hdC := (hfs C hC).2
    obtain ⟨l, hl, h₁⟩ := hdC.meets hu hy
    have h₁ := h₁.resolve_right fun h₂ => hdC.sound₂ u hu y hy l hl h₂ hyC
    have hkf := restrict_mem_finSeq hy.1 hk
    have hlf := restrict_mem_finSeq hy.1 hl
    obtain ⟨m, hm, hkm, hlm⟩ := exists_nat_max hk hl
    have hmf := restrict_mem_finSeq hy.1 hm
    have hle : ∀ {i}, i ⊆ m → y ↾ i ⊆ y ↾ m := fun {i} hi => by
      rw [← restrict_restrict_of_subset hi]; exact restrict_subset _ _
    exact ((hVm' _ hkf u).1 h).2 _ hmf (hle hkm) (hmono _ hlf _ hmf (hle hlm) u
      ((hVm _ hlf u).2 ⟨hu, C, hC, h₁⟩))

/-- **Every member of the algebra is decided along generic reals.** -/
theorem exists_ansDec (hcq : c ∈ OD q) (hjq : j ∈ OD q) :
    ∀ W ∈ IB q ((ω : M) ^ (ω : M)), ∃ G ∈ OD q, AnsDec q c j W G := by
  refine IB.induction (reals_mem_OD q) (subset_refl _)
    (P := fun W => ∃ G ∈ OD q, AnsDec q c j W G) ?_
    (fun n hn m hm => exists_ansDec_basic hc hj hcq hjq hn hm)
    (fun W _ ⟨G, hG, h⟩ => ⟨_, ?_, h.compl hc hj⟩)
    fun E hE h => exists_ansDec_sUnion hcq hjq hE fun C hC => (h C hC).2
  · have h₁ := AnsDec.kdef (K := Set.univ) (kelem_univ q) (kelem_univ c) (kelem_univ j)
    have h₂ := kelem_univ q
    refine KDef.definable (K := Set.univ) (k := 1) ?_
    clear * - h₁ h₂
    generalize AnsDec q c j = P at h₁ ⊢; kdefinability
  · exact OD.fun₁ (fun G => ⟨kpair.π₂ G, kpair.π₁ G⟩ₖ) (by kdefinability) hG

end

end ADPlus
