import ADPlus.LocalBorel
import ADPlus.MeasureGluing
import ADPlus.CountableReals
import ADPlus.DegreeSystemExists

/-!
# Woodin's theorem under `AD_ℝ`: every set of reals is `∞`-Borel

`ADReal.isInfBorel`. The published proof (Larson, *Extensions of the Axiom of Determinacy*, Theorems
11.18 and 11.19) assumes `AD` and Uniformization and uses forcing over models of the form HOD. The
proof here follows the same idea without forcing and without inner models. For every countable
closed set `s` of reals the set `A ∩ s` is generated inside `OD ⟨q, s⟩` from the basic sets
(`IsLocal.inter_mem_IB`); this uses Uniformization once. These local codes are glued along Solovay's
normal measure (`IsDegSys.mem_IB_of_alm`).

The theorem gives more: every set of reals in `OD q'` is in `IB q (ω ^ ω)` for a suitable `q`
(`ADReal.exists_mem_IB`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A countable nonempty set is a countable alphabet. -/
lemma isAlphabet_of_enumerates {e Y : M} (he : Enumerates e Y) : IsAlphabet Y := by
  refine ⟨⟨_, value_mem he.1 zero_mem_ω⟩, ?_⟩
  obtain ⟨u, hu₁, hu₂⟩ := exists_enumeration (M := M)
  have hc : ∀ t ∈ finSeq (ω : M), compose t e ∈ finSeq Y := fun t ht => by
    obtain ⟨n, hn, ht⟩ := mem_finSeq_iff.1 ht
    exact mem_finSeq_iff.2 ⟨n, hn, compose_function ht he.1⟩
  obtain ⟨E, hE⟩ := separation_exists ((ω : M) ×ˢ finSeq Y)
      (fun z => ∃ t ∈ finSeq (ω : M), ⟨kpair.π₁ z, t⟩ₖ ∈ u ∧
    kpair.π₂ z = compose t e) (by clear * -; definability)
  have hE' : ∀ n s, ⟨n, s⟩ₖ ∈ E ↔ (n ∈ (ω : M) ∧ s ∈ finSeq Y) ∧ ∃ t ∈ finSeq (ω : M),
      ⟨n, t⟩ₖ ∈ u ∧ s = compose t e :=
    fun n s => by rw [hE]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨E, fun n s s' h h' => ?_, fun s hs => ?_⟩
  · obtain ⟨-, t, -, h₁, rfl⟩ := (hE' _ _).1 h
    obtain ⟨-, t', -, h₁', rfl⟩ := (hE' _ _).1 h'
    rw [hu₁ _ _ _ h₁ h₁']
  · obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 hs
    obtain ⟨t, ht, rfl⟩ := exists_indices he.1 (he.range_eq.symm ▸ hs)
    have htf := mem_finSeq_iff.2 ⟨n, hn, ht⟩
    obtain ⟨m, hm, hmt⟩ := hu₂ t htf
    exact ⟨m, hm, (hE' _ _).2 ⟨⟨hm, hc t htf⟩, t, htf, hmt, rfl⟩⟩

/-- **Wellorderable sets of subsets of a countable set are countable.** -/
theorem IsDegSys.exists_enumerates_of_wo {j c F : M} (h : IsDegSys j c F) (hM : M ⊨ ZF)
    (hAD : AD M) (hDC : DCReal M)
    {s e Z : M} (he : Enumerates e s) (hZ : ∀ C ∈ Z, C ⊆ s) (hwo : WO Z) (hne : ∃ C, C ∈ Z) : ∃ e',
        Enumerates e' Z := by
  -- code `C ⊆ s` by the set of all `n` with `e(n) ∈ C`
  let tr : M → M := fun C => {n ∈ (ω : M) ; e ‘ n ∈ C}
  have htr : ∀ C n, n ∈ tr C ↔ n ∈ (ω : M) ∧ e ‘ n ∈ C := fun C n => mem_sep_iff
  have htrd : ℒₛₑₜ-function₁ tr := by
    have : ℒₛₑₜ-relation (fun a C : M => ∀ n, n ∈ a ↔ n ∈ (ω : M) ∧ e ‘ n ∈ C) :=
        by clear * -; definability
    exact this.of_iff fun v => by rw [mem_ext_iff]; simp only [htr]; exact Iff.rfl
  have hinj : ∀ C ∈ Z, ∀ D ∈ Z, tr C = tr D → C = D := by
    have key : ∀ C ∈ Z, ∀ D ∈ Z, tr C = tr D → C ⊆ D := fun C hC D _ hCD x hx => by
      obtain ⟨n, hn, rfl⟩ := he.2 x (hZ C hC x hx)
      have := (htr C n).2 ⟨hn, hx⟩
      rw [hCD] at this; exact ((htr D n).1 this).2
    exact fun C hC D hD h => subset_antisymm (key C hC D hD h) (key D hD C hC h.symm)
  clear_value tr
  obtain ⟨T, hT⟩ := replacement_exists Z tr htrd
  -- the inverse of `tr`
  obtain ⟨R, hR⟩ := separation_exists (T ×ˢ Z) (fun z => tr (kpair.π₂ z) = kpair.π₁ z)
      (by clear * - htrd; definability)
  have hR' : ∀ a C, ⟨a, C⟩ₖ ∈ R ↔ (a ∈ T ∧ C ∈ Z) ∧ tr C = a := fun a C => by
    rw [hR]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hRv : ∀ C ∈ Z, R ‘ (tr C) = C := fun C hC => value_eq_of_unique
    ((hR' _ _).2 ⟨⟨(hT _).2 ⟨C, hC, rfl⟩, hC⟩, rfl⟩) fun D hD =>
        hinj D ((hR' _ _).1 hD).1.2 C hC ((hR' _ _).1 hD).2
  have hTZ : ∀ a ∈ T, ∃ C ∈ Z, a = tr C := fun a ha => (hT a).1 ha
  have hTwo : WO T := hwo.of_injection (fun a => R ‘ a) (by clear * -; definability) fun a ha => by
    obtain ⟨C, hC, rfl⟩ := hTZ a ha
    rw [hRv C hC]
    refine ⟨hC, fun b hb hab => ?_⟩
    obtain ⟨D, hD, rfl⟩ := hTZ b hb
    rw [hRv D hD] at hab; rw [hab]
  obtain ⟨γ, g, ⟨hγ, w, hw⟩, hg, hgi, hgs⟩ := h.countable_of_wo hM hAD hDC (X := T)
      (fun a ha n hn => by
    obtain ⟨C, hC, rfl⟩ := hTZ a ha; exact ((htr C n).1 hn).1) hTwo
  obtain ⟨C₀, hC₀⟩ := hne
  obtain ⟨E, hE⟩ := separation_exists ((ω : M) ×ˢ Z)
      (fun z => g ‘ (tr (kpair.π₂ z)) = w ‘ (kpair.π₁ z) ∨
    ((∀ D ∈ Z, g ‘ (tr D) ≠ w ‘ (kpair.π₁ z)) ∧ kpair.π₂ z = C₀)) (by clear * - htrd; definability)
  have hE' : ∀ n C, ⟨n, C⟩ₖ ∈ E ↔ (n ∈ (ω : M) ∧ C ∈ Z) ∧ (g ‘ (tr C) = w ‘ n ∨
      ((∀ D ∈ Z, g ‘ (tr D) ≠ w ‘ n) ∧ C = C₀)) := fun n C => by
    rw [hE]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hTm : ∀ C ∈ Z, tr C ∈ T := fun C hC => (hT _).2 ⟨C, hC, rfl⟩
  have hu : ∀ n, ∀ C ∈ Z, g ‘ (tr C) = w ‘ n → ∀ D, ⟨n, D⟩ₖ ∈ E → D = C := fun n C hC hCn D hD => by
    obtain ⟨⟨-, hDZ⟩, h' | ⟨h', -⟩⟩ := (hE' _ _).1 hD
    · exact hinj D hDZ C hC (hgi _ (hTm D hDZ) _ (hTm C hC) (h'.trans hCn.symm))
    · exact absurd hCn (h' C hC)
  have hEf : E ∈ Z ^ (ω : M) := by
    refine mem_function.intro (fun z hz => ((hE z).1 hz).1) fun n hn => ?_
    by_cases hex : ∃ C ∈ Z, g ‘ (tr C) = w ‘ n
    · obtain ⟨C, hC, hCn⟩ := hex
      exact ⟨C, (hE' _ _).2 ⟨⟨hn, hC⟩, .inl hCn⟩, hu n C hC hCn⟩
    · push Not at hex
      refine ⟨C₀, (hE' _ _).2 ⟨⟨hn, hC₀⟩, .inr ⟨hex, rfl⟩⟩, fun D hD => ?_⟩
      obtain ⟨⟨-, hDZ⟩, h' | ⟨-, h'⟩⟩ := (hE' _ _).1 hD
      · exact absurd h' (hex D hDZ)
      · exact h'
  refine ⟨E, hEf, fun C hC => ?_⟩
  obtain ⟨n, hn, hwn⟩ := hw _ (value_mem hg (hTm C hC))
  exact ⟨n, hn, value_eq hEf ((hE' _ _).2 ⟨⟨hn, hC⟩, .inl hwn.symm⟩)⟩

/-- The local step for a countable closed set. -/
theorem IsDegSys.inter_mem_IB {j c F f q A s : M} (h : IsDegSys j c F) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M)
    (hf : ∀ w ∈ (ω : M) ^ (ω : M), DecisionCode j c A w (f ‘ w)) (hjc : (⟨⟨j, c⟩ₖ, f⟩ₖ : M) ∈ OD q)
        (hs : IsCSet j F s) :
    A ∩ s ∈ IB ⟨q, s⟩ₖ s := by
  have hK := OD.isDefClosed (⟨q, s⟩ₖ : M)
  obtain ⟨hq, hsp⟩ := of_kpair_OD (self_mem_OD (⟨q, s⟩ₖ : M))
  obtain ⟨hjc, hfp⟩ := of_kpair_OD (OD.subset_of_mem hq hjc)
  obtain ⟨e, he⟩ := hs.enum
  obtain ⟨Y, hYp, hY⟩ : ∃ Y ∈ OD (⟨q, s⟩ₖ : M), ∀ C, C ∈ Y ↔ C ∈ ℘ s ∧ C ∈ IB ⟨q, s⟩ₖ s ∧ C ≠ ∅ :=
      by
    have hPs : ℘ s ∈ OD (⟨q, s⟩ₖ : M) := by
      have := hK.fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability) (v := ![s])
          (by simpa using hsp)
      simpa using this
    refine hK.sep_mem ?_ hPs
    have h₁ : KElem (OD (⟨q, s⟩ₖ : M)) (⟨q, s⟩ₖ : M) := .of_mem (self_mem_OD _)
    have h₂ : KElem (OD (⟨q, s⟩ₖ : M)) s := .of_mem hsp
    generalize (⟨q, s⟩ₖ : M) = p at h₁ h₂ ⊢
    clear * - h₁ h₂; kdefinability
  have hY' : ∀ C, C ∈ Y ↔ C ∈ IB ⟨q, s⟩ₖ s ∧ C ≠ ∅ := fun C => by
    rw [hY]; exact ⟨fun h => h.2, fun h => ⟨mem_power_iff.2 (IB.sub h.1), h⟩⟩
  have hsY : s ∈ Y := (hY' s).2 ⟨IB.whole hsp, ne_empty_iff.2 ⟨_, value_mem he.1 zero_mem_ω⟩⟩
  obtain ⟨e', he'⟩ := h.exists_enumerates_of_wo hM hAD hDC he (Z := Y)
      (fun C hC => IB.sub ((hY' C).1 hC).1)
    (OD.wo fun C hC => IB.mem_OD ((hY' C).1 hC).1) ⟨s, hsY⟩
  exact IsLocal.inter_mem_IB (c := c) (f := f) (Y := Y)
      ⟨hsp, hs.sub, h.coding, h.seq, h.inj, hf, hY',
    isAlphabet_of_enumerates he', hK.kpair_mem hjc (hK.kpair_mem hfp hYp)⟩ hM hAD hDC

/-- Every set of reals is generated from the basic sets inside `OD q`, for a suitable parameter `q`.
-/
theorem ADReal.exists_mem_IB (hM : M ⊨ ZF) (hR : ADReal M) {A : M} (hA : A ⊆ (ω : M) ^ (ω : M)) :
    ∃ q, A ∈ IB q ((ω : M) ^ (ω : M)) := by
  have hAD := hR.ad hM
  obtain ⟨j, c, F, h⟩ := exists_isDegSys (M := M)
  obtain ⟨f, hf⟩ := exists_unifCode hM hAD (hR.uniformization hM) h.coding h.seq h.inj A
  have hq := self_mem_OD (⟨F, ⟨⟨j, c⟩ₖ, f⟩ₖ⟩ₖ : M)
  obtain ⟨hF, hq'⟩ := of_kpair_OD hq
  have hj := (of_kpair_OD (of_kpair_OD hq').1).1
  refine ⟨_, h.mem_IB_of_alm hM hR hj hF hA ?_⟩
  exact (IsDegSys.alm_mem (j := j) (F := F) (value_mem h.coding.1 zero_mem_ω)).mono fun s hs _ =>
    h.inter_mem_IB hM hAD (hR.dcReal hM) hf hq' hs

/-- **Woodin's theorem under `AD_ℝ`**: every set of reals is `∞`-Borel. -/
theorem ADReal.isInfBorel (hM : M ⊨ ZF) (hR : ADReal M) {A : M} (hA : A ⊆ (ω : M) ^ (ω : M)) :
    IsInfBorel ((ω : M) ^ (ω : M)) A := by
  obtain ⟨q, hq⟩ := hR.exists_mem_IB hM hA
  exact IB.isInfBorel hM hq

end ADPlus
