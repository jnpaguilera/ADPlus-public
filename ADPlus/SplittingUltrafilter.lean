import ADPlus.IndependentFamily

/-!
# The ultrafilter split by all undefinable reals

`exists_split_isUF`; see the previous module for an explanation.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One of the sets `a ∩ pat c w` and `a \ pat c w` is bounded. -/
def NoSpl (c w a : M) : Prop := (∃ m ∈ (ω : M), ∀ i ∈ a, i ∈ pat c w → i ∈ m) ∨
  ∃ m ∈ (ω : M), ∀ i ∈ a, i ∉ pat c w → i ∈ m

instance NoSpl.kdefinable {K : Set M} : KDef₃ K (NoSpl : M → M → M → Prop) := by
  unfold NoSpl; kdefinability

/-- `a` is not split for infinitely many reals: every finite sequence of reals omits one. -/
def Thin (c a : M) : Prop := ∀ v ∈ finSeq ((ω : M) ^ (ω : M)), ∃ w ∈ (ω : M) ^ (ω : M),
  (∀ k ∈ domain v, v ‘ k ≠ w) ∧ NoSpl c w a

instance Thin.kdefinable {K : Set M} : KDef₂ K (Thin : M → M → Prop) := by
  unfold Thin; kdefinability

/-- Concatenation, as far as it is needed here. -/
lemma exists_concat {X D₁ : M} (hD₁ : D₁ ∈ finSeq X) : ∀ n ∈ (ω : M), ∀ D₂ ∈ X ^ n, ∃ D ∈ finSeq X,
    (∀ k ∈ domain D₁, ∃ l ∈ domain D, D ‘ l = D₁ ‘ k) ∧
      ∀ k ∈ n, ∃ l ∈ domain D, D ‘ l = D₂ ‘ k := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact fun D₂ _ => ⟨D₁, hD₁, fun k hk => ⟨k, hk, rfl⟩, fun k hk => absurd hk not_mem_empty⟩
  · intro n hn ih D₂ hD₂
    have hsub : n ⊆ succ n := fun z hz => mem_succ_iff.2 (.inr hz)
    obtain ⟨D, hD, h₁, h₂⟩ := ih _ (restrict_mem_function' hD₂ hsub)
    obtain ⟨hd, hDd⟩ := fs_dom hD
    have hy := value_mem hD₂ (mem_succ_self n)
    have hD' := append_mem_function hDd hy
    have hdom := domain_eq_of_mem_function hD'
    have hold : ∀ l ∈ domain D, (append D (D₂ ‘ n)) ‘ l = D ‘ l := fun l hl => by
      rw [← value_restrict' hD' (fun z hz => mem_succ_iff.2 (.inr hz)) hl, append_restrict hDd hy]
    refine ⟨_, (append_fs hD hy).1, fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨l, hl, h⟩ := h₁ k hk
      exact ⟨l, hdom.symm ▸ mem_succ_iff.2 (.inr hl), (hold l hl).trans h⟩
    · rcases mem_succ_iff.1 hk with rfl | hk
      · exact ⟨_, hdom.symm ▸ mem_succ_self _, append_value hDd hy⟩
      · obtain ⟨l, hl, h⟩ := h₂ k hk
        rw [value_restrict' hD₂ hsub hk] at h
        exact ⟨l, hdom.symm ▸ mem_succ_iff.2 (.inr hl), (hold l hl).trans h⟩

/-- Distinct reals that do not split the members of a finite sequence of thin sets. -/
lemma exists_distinct {c D l : M} (hD : ∀ k ∈ l, Thin c (D ‘ k)) : ∀ n ∈ (ω : M), n ⊆ l →
    ∃ W ∈ ((ω : M) ^ (ω : M)) ^ n, (∀ k ∈ n, ∀ k' ∈ n, W ‘ k = W ‘ k' → k = k') ∧
      ∀ k ∈ n, NoSpl c (W ‘ k) (D ‘ k) := by
  have hd : ℒₛₑₜ-relation₃[M] NoSpl := KDef.definable (K := (∅ : Set M)) inferInstance
  apply naturalNumber_induction
  · clear * - hd; definability
  · intro _
    refine ⟨∅, ?_, fun k hk => absurd hk not_mem_empty, fun k hk => absurd hk not_mem_empty⟩
    exact mem_function.intro (by simp) fun k hk => absurd hk not_mem_empty
  · intro n hn ih hnl
    have hsub : n ⊆ succ n := fun z hz => mem_succ_iff.2 (.inr hz)
    obtain ⟨W, hW, h₁, h₂⟩ := ih (subset_trans hsub hnl)
    obtain ⟨w, hw, hne, hns⟩ := hD n (hnl n (mem_succ_self n)) W (mem_finSeq_iff.2 ⟨n, hn, hW⟩)
    rw [domain_eq_of_mem_function hW] at hne
    have hW' := append_mem_function hW hw
    have hold : ∀ k ∈ n, (append W w) ‘ k = W ‘ k := fun k hk => by
      rw [← value_restrict' hW' hsub hk, append_restrict hW hw]
    have hlast := append_value hW hw
    refine ⟨_, hW', fun k hk k' hk' h => ?_, fun k hk => ?_⟩
    · rcases mem_succ_iff.1 hk with rfl | hk <;> rcases mem_succ_iff.1 hk' with rfl | hk'
      · rfl
      · rw [hlast, hold k' hk'] at h; exact absurd h.symm (hne k' hk')
      · rw [hlast, hold k hk] at h; exact absurd h (hne k hk)
      · rw [hold k hk, hold k' hk'] at h; exact h₁ k hk k' hk' h
    · rcases mem_succ_iff.1 hk with rfl | hk
      · rw [hlast]; exact hns
      · rw [hold k hk]; exact h₂ k hk

section
variable {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
  (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)

include hc hci

/-- `ω` is not the union of a finite set and of finitely many thin sets. -/
lemma not_covered {D l m : M} (hl : l ∈ (ω : M)) (hD : ∀ k ∈ l, Thin c (D ‘ k) ∧ D ‘ k ⊆ (ω : M))
    (hm : m ∈ (ω : M)) : ∃ i ∈ (ω : M), i ∉ m ∧ ∀ k ∈ l, i ∉ D ‘ k := by
  obtain ⟨W, hW, hi, hns⟩ := exists_distinct (fun k hk => (hD k hk).1) l hl (subset_refl _)
  obtain ⟨B, hB⟩ := separation_exists l
    (fun k => ∃ m ∈ (ω : M), ∀ i ∈ D ‘ k, i ∈ pat c (W ‘ k) → i ∈ m) (by clear * -; definability)
  obtain ⟨b, hb, hbB⟩ := eventually_forall (fun k b => k ∈ l → ∀ i ∈ D ‘ k,
      (i ∈ pat c (W ‘ k) ↔ k ∈ B) → i ∈ b) (by clear * -; definability) (fun k _ => by
    by_cases hkl : k ∈ l
    · by_cases hkB : k ∈ B
      · obtain ⟨m, hm, h⟩ := ((hB k).1 hkB).2
        exact ⟨m, hm, fun b _ hmb _ i hi h' => hmb i (h i hi (h'.2 hkB))⟩
      · obtain ⟨m, hm, h⟩ := (hns k hkl).resolve_left fun h => hkB ((hB k).2 ⟨hkl, h⟩)
        exact ⟨m, hm, fun b _ hmb _ i hi h' => hmb i (h i hi fun h'' => hkB (h'.1 h''))⟩
    · exact ⟨0, zero_mem_ω, fun b _ _ h => absurd h hkl⟩) l hl
  obtain ⟨m', hm', hmm', hbm'⟩ := exists_nat_max hm hb
  obtain ⟨i, hiω, him, hiB⟩ := exists_pattern hc hci hl hW hi (fun k hk => ((hB k).1 hk).1) hm'
  exact ⟨i, hiω, fun h => him (hmm' i h), fun k hk h =>
    him (hbm' i (hbB b hb (subset_refl _) k hk hk i h (hiB k hk)))⟩

/-- The ideal generated by the thin sets and the finite sets. -/
lemma exists_isIdeal {p : M} (hcp : c ∈ OD p) : ∃ J, IsIdeal p J ∧
    ∀ a ∈ OD p, a ⊆ (ω : M) → Thin c a → a ∈ J := by
  have hK := OD.isDefClosed p
  have hP := OD.fun₁ (p := p) power inferInstance (OD.omega p)
  have hkp : KElem (OD p) p := .of_mem (self_mem_OD p)
  have hkc : KElem (OD p) c := .of_mem hcp
  obtain ⟨Th, hTh, hThm⟩ := hK.sep_mem (A := ℘ (ω : M)) (P := fun a => a ∈ OD p ∧ Thin c a)
    (by clear * - hkp hkc; kdefinability) hP
  have hkT : KElem (OD p) Th := .of_mem hTh
  obtain ⟨J, hJ, hJm⟩ := hK.sep_mem (A := ℘ (ω : M)) (P := fun a => a ∈ OD p ∧
      ∃ D ∈ finSeq Th, ∃ m ∈ (ω : M), ∀ i ∈ a, i ∈ m ∨ ∃ k ∈ domain D, i ∈ D ‘ k)
    (by clear * - hkp hkT; kdefinability) hP
  have hD₀ : ∀ k ∈ domain (∅ : M), k ∈ (∅ : M) := fun k hk => by rwa [domain_empty] at hk
  refine ⟨J, ⟨hJ, fun m hm => (hJm m).2 ⟨mem_power_iff.2 (subset_omega_of_mem m hm), OD.nat hm, ∅,
    empty_mem_finSeq _, m, hm, fun i hi => .inl hi⟩, fun a ha b hb hba => ?_, fun a ha b hb => ?_,
    fun h => ?_⟩, fun a ha haω hat => ?_⟩
  · obtain ⟨h₁, -, D, hD, m, hm, h⟩ := (hJm a).1 ha
    exact (hJm b).2 ⟨mem_power_iff.2 (subset_trans hba (mem_power_iff.1 h₁)), hb, D, hD, m, hm,
      fun i hi => h i (hba i hi)⟩
  · obtain ⟨h₁, h₂, D, hD, m, hm, h⟩ := (hJm a).1 ha
    obtain ⟨h₁', h₂', D', hD', m', hm', h'⟩ := (hJm b).1 hb
    obtain ⟨hd', hDd'⟩ := fs_dom hD'
    obtain ⟨E, hE, e₁, e₂⟩ := exists_concat hD _ hd' D' hDd'
    obtain ⟨n, hn, hmn, hmn'⟩ := exists_nat_max hm hm'
    refine (hJm _).2 ⟨mem_power_iff.2 fun i hi => ?_, hK.union_mem h₂ h₂', E, hE, n, hn,
      fun i hi => ?_⟩
    · exact (mem_union_iff.1 hi).elim (mem_power_iff.1 h₁ i) (mem_power_iff.1 h₁' i)
    · rcases mem_union_iff.1 hi with hi | hi
      · rcases h i hi with h₃ | ⟨k, hk, h₃⟩
        · exact .inl (hmn i h₃)
        · obtain ⟨l, hl, hlk⟩ := e₁ k hk; exact .inr ⟨l, hl, hlk ▸ h₃⟩
      · rcases h' i hi with h₃ | ⟨k, hk, h₃⟩
        · exact .inl (hmn' i h₃)
        · obtain ⟨l, hl, hlk⟩ := e₂ k hk; exact .inr ⟨l, hl, hlk ▸ h₃⟩
  · obtain ⟨-, -, D, hD, m, hm, h⟩ := (hJm _).1 h
    obtain ⟨hd, hDd⟩ := fs_dom hD
    obtain ⟨i, hi, him, h'⟩ := not_covered hc hci hd (fun k hk => by
      obtain ⟨h₁, -, h₂⟩ := (hThm _).1 (value_mem hDd hk)
      exact ⟨h₂, mem_power_iff.1 h₁⟩) hm
    rcases h i hi with h₁ | ⟨k, hk, h₁⟩
    exacts [him h₁, h' k hk h₁]
  · have haT : a ∈ Th := (hThm a).2 ⟨mem_power_iff.2 haω, ha, hat⟩
    obtain ⟨n, hn, h0⟩ := mem_finSeq_iff.1 (empty_mem_finSeq Th)
    refine (hJm a).2 ⟨mem_power_iff.2 haω, ha, _, (append_fs (empty_mem_finSeq Th) haT).1, 0,
      zero_mem_ω, fun i hi => .inr ⟨n, ?_, ?_⟩⟩
    · rw [domain_eq_of_mem_function (append_mem_function h0 haT)]; exact mem_succ_self n
    · rw [append_value h0 haT]; exact hi

/-- **An ultrafilter that is split by all reals outside `OD p`.** -/
theorem exists_split_isUF {p : M} (hcp : c ∈ OD p) : ∃ U, IsUF p U ∧ ∀ a ∈ U,
    ∀ w ∈ (ω : M) ^ (ω : M), w ∉ OD p → (∃ i ∈ a, i ∈ pat c w) ∧ ∃ i ∈ a, i ∉ pat c w := by
  obtain ⟨J, hJ, hthin⟩ := exists_isIdeal hc hci hcp
  obtain ⟨U, hU, hUJ⟩ := exists_isUF hJ
  refine ⟨U, hU, fun a ha w hw hwp => ?_⟩
  have hap := hU.mem_OD a ha
  have hnt : ¬ Thin c a := fun h => hUJ a ha (hthin a hap (hU.sub a ha) h)
  unfold Thin at hnt
  push Not at hnt
  obtain ⟨v, hv, h⟩ := hnt
  obtain ⟨T, hT, hTm⟩ := (OD.isDefClosed p).sep_mem (A := (ω : M) ^ (ω : M))
    (P := fun w => NoSpl c w a) (by
      have h₁ : KElem (OD p) c := .of_mem hcp
      have h₂ : KElem (OD p) a := .of_mem hap
      clear * - h₁ h₂; kdefinability) (reals_mem_OD p)
  have hns : ¬ NoSpl c w a := fun hns => hwp <|
    OD.of_finite hT (fun w hw => ((hTm w).1 hw).1) (fs_dom hv).1 (v := v) (fun w hw => by
      obtain ⟨hw, hns⟩ := (hTm w).1 hw
      by_contra! hcon
      exact h w hw hcon hns) w ((hTm w).2 ⟨hw, hns⟩)
  constructor
  · by_contra! hcon
    exact hns (.inl ⟨0, zero_mem_ω, fun i hi h' => absurd h' (hcon i hi)⟩)
  · by_contra! hcon
    exact hns (.inr ⟨0, zero_mem_ω, fun i hi h' => absurd (hcon i hi) h'⟩)

end

end ADPlus
