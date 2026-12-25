import ADPlus.ChainCategory
import ADPlus.BorelFamily

/-!
# A nonselfdual set at the cut

If the cut has uncountable cofinality then `K` is closed
under countable unions and some set whose rank is the cut is not reducible to its complement
(`IsCut.exists_nonselfdual`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- No function on `ω` is cofinal in `lam`. (`f ‘ n` is `∅` outside the domain of `f`.) -/
def UncountableCof (lam : M) : Prop :=
  ∀ f : M, (∀ n ∈ (ω : M), f ‘ n ∈ lam) → ∃ β ∈ lam, ∀ n ∈ (ω : M), f ‘ n ∈ β

namespace IsCut
variable {ρ lam : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
  (hDC : DCReal M) (hcf : UncountableCof lam)
include h hK hM hAD hDC hcf

/-- `K` is closed under countable sequences of sets of reals. -/
theorem seq_mem' {B : M} (hBf : IsFunction B) (hBd : domain B = ω)
    (hB : ∀ n ∈ (ω : M), B ‘ n ⊆ (ω : M) ^ (ω : M) ∧ B ‘ n ∈ K) : B ∈ K := by
  obtain ⟨f, hf⟩ := exists_graph' (ω : M) (fun n => ρ ‘ (B ‘ n)) (by clear * -; definability)
  obtain ⟨β, hβ, h'⟩ := hcf f fun n hn => by
    rw [hf n hn]; exact (h.mem_iff _ (hB n hn).1).1 (hB n hn).2
  have hβo : IsOrdinal β := .of_mem (h := h.ord) hβ
  exact h.seq_mem hK hM hAD hDC hBf hBd (fun n hn => (hB n hn).1) hβ fun n hn => by
    have := h' n hn; rw [hf n hn] at this; exact hβo.transitive _ this

/-- Countable unions, in the form used later: `B` is given by a definable function in Lean. -/
theorem iUnion_mem (B : M → M) (hBd : ℒₛₑₜ-function₁ B)
    (hB : ∀ n ∈ (ω : M), B n ⊆ (ω : M) ^ (ω : M) ∧ B n ∈ K) {U : M}
    (hU : ∀ x, x ∈ U ↔ ∃ n ∈ (ω : M), x ∈ B n) : U ∈ K := by
  obtain ⟨Y, hY⟩ := replacement_exists ω B hBd
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M)) (Y := Y) B hBd fun x hx =>
      (hY _).2 ⟨x, hx, rfl⟩
  have hv : ∀ n ∈ (ω : M), f ‘ n = B n := fun n hn => value_eq hf ((hfr _ _).2 ⟨hn, rfl⟩)
  have hfK := h.seq_mem' hK hM hAD hDC hcf (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
    fun n hn => (hv n hn).symm ▸ hB n hn
  have key : ∀ x, x ∈ U ↔ ∃ n ∈ (ω : M), x ∈ f ‘ n := fun x => by
    rw [hU]; exact exists_congr fun n => and_congr_right fun hn => by rw [hv n hn]
  exact hK.closed.mem_of_unique (P := fun U => ∀ x, x ∈ U ↔ ∃ n ∈ (ω : M), x ∈ f ‘ n)
    (by clear * - hfK; kdefinability) key fun U' h' => by ext x; rw [h', key]

/-- The section of `A` at the first letter `n`. -/
noncomputable def _root_.ADPlus.sect (A n : M) : M := {y ∈ (ω : M) ^ (ω : M) ; cons n y ∈ A}

omit h hK hM hAD hDC hcf in
lemma _root_.ADPlus.mem_sect_iff {A n y : M} : y ∈ sect A n ↔ y ∈ (ω : M) ^ (ω : M) ∧
    cons n y ∈ A := by
  simp only [sect, mem_sep_iff]

omit h hK hM hAD hDC hcf in
instance _root_.ADPlus.sect_definable : ℒₛₑₜ-function₂[M] sect := by
  have : ℒₛₑₜ-relation₃[M] (fun a A n => ∀ y, y ∈ a ↔ y ∈ (ω : M) ^ (ω : M) ∧ cons n y ∈ A) := by
    definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_sect_iff]
  exact Iff.rfl

omit h hK hM hAD hDC hcf in
lemma _root_.ADPlus.sect_wle {A n : M} (hn : n ∈ (ω : M)) : WLE (sect A n) A := by
  refine wle_of_function (cons n) (by clear * -; definability) (fun x hx => (cons_real hn hx).1)
    (fun p hp k hk => ⟨k, hk, fun q hq hqp => ?_⟩) fun x => mem_sect_iff
  rcases zero_or_succ k hk with rfl | ⟨m, hm, rfl⟩
  · rw [(cons_real hn hq).2.1, (cons_real hn hp).2.1]
  · rw [(cons_real hn hq).2.2 m hm, (cons_real hn hp).2.2 m hm]
    exact (restrict_eq_iff hp hq hk).1 hqp m (mem_succ_self m)

/-- A set all of whose sections are in `K` is in `K`. -/
theorem mem_of_sect {A : M} (hA : A ⊆ (ω : M) ^ (ω : M)) (hs : ∀ n ∈ (ω : M), sect A n ∈ K)
    : A ∈ K := by
  obtain ⟨Y, hY⟩ := replacement_exists (ω : M) (sect A) (by clear * -; definability)
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M)) (Y := Y) (sect A) (by clear * -; definability)
    fun x hx => (hY _).2 ⟨x, hx, rfl⟩
  have hv : ∀ n ∈ (ω : M), f ‘ n = sect A n := fun n hn => value_eq hf ((hfr _ _).2 ⟨hn, rfl⟩)
  have hfK := h.seq_mem' hK hM hAD hDC hcf (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
    fun n hn => by rw [hv n hn]; exact ⟨fun y hy => (mem_sect_iff.1 hy).1, hs n hn⟩
  have key : ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ tl x ∈ f ‘ (x ‘ 0) := fun x => by
    constructor
    · intro hx
      have hxR := hA x hx
      obtain ⟨h₁, h₂⟩ := tl_real hxR
      rw [hv _ (value_mem hxR zero_mem_ω), mem_sect_iff, h₂]; exact ⟨hxR, h₁, hx⟩
    · rintro ⟨hxR, hx⟩
      rw [hv _ (value_mem hxR zero_mem_ω), mem_sect_iff, (tl_real hxR).2] at hx; exact hx.2
  exact hK.closed.mem_of_unique (P := fun A => ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧
    tl x ∈ f ‘ (x ‘ 0)) (by clear * - hfK; kdefinability) key fun A' h' => by ext x; rw [h', key]

/-- There is a set of rank `lam` that is not reducible to its complement. -/
theorem exists_nonselfdual : ∃ A ⊆ (ω : M) ^ (ω : M), ρ ‘ A = lam ∧
    ¬ WLE A (((ω : M) ^ (ω : M)) \ A) := by
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  obtain ⟨A₀, hA₀, hA₀l⟩ := h.attained
  obtain ⟨S, hS⟩ := separation_exists (℘ ((ω : M) ^ (ω : M))) (fun A => ρ ‘ A = lam)
    (by clear * -; definability)
  have hSi : IsRealImage S := h.rk.isRealImage_le hM hAD hDC hA₀ fun A hA => by
    obtain ⟨h₁, h₂⟩ := (hS A).1 hA
    exact ⟨mem_power_iff.1 h₁, by rw [h₂, hA₀l]⟩
  obtain ⟨A, hA, hmin⟩ := hAD.sPrec_wellfounded hM hDC hc hSi
    ⟨A₀, (hS _).2 ⟨mem_power_iff.2 hA₀, hA₀l⟩⟩
  obtain ⟨hAR, hAl⟩ := (hS A).1 hA
  have hAR := mem_power_iff.1 hAR
  refine ⟨A, hAR, hAl, ?_⟩
  -- some section of `A` is not in `K`; its rank is `lam`
  have hsub : ∀ n, sect A n ⊆ (ω : M) ^ (ω : M) := fun n y hy => (mem_sect_iff.1 hy).1
  obtain ⟨n, hn, hnK⟩ : ∃ n ∈ (ω : M), sect A n ∉ K := by
    by_contra! hcon
    have := (h.mem_iff A hAR).1 (h.mem_of_sect hK hM hAD hDC hcf hAR hcon)
    rw [hAl] at this; exact mem_irrefl _ this
  have hnl : ρ ‘ (sect A n) = lam := by
    have h₁ := h.rk.le_of_wle hAR (sect_wle (A := A) hn)
    have := h.rk.isOrdinal (hsub n)
    have := h.ord
    rw [hAl] at h₁
    exact (IsOrdinal.subset_iff.1 h₁).resolve_right fun h₂ => hnK ((h.mem_iff _ (hsub n)).2 h₂)
  have hnS := hmin _ ((hS _).2 ⟨mem_power_iff.2 (hsub n), hnl⟩)
  have hAn : ∀ y, y ∈ sect A n ↔ y ∈ (ω : M) ^ (ω : M) ∧ cons n y ∈ A := fun y => mem_sect_iff
  generalize sect A n = B at hAn hnS
  -- the two games for `A` and `B`
  rcases hAD.functional hM hc hci (fun x y => x ∈ A ↔ y ∉ B) (by clear * -; definability) with
    ⟨s, hs, hsw⟩ | ⟨t, ht, htw⟩
  · rcases hAD.functional hM hc hci (fun x y => x ∈ A ↔ y ∈ B) (by clear * -; definability) with
      ⟨s', hs', hsw'⟩ | ⟨t, ht, htw⟩
    · exact absurd ⟨s, hs, s', hs', fun w hw => ⟨(hsw w hw).2, (hsw' w hw).2⟩⟩ hnS
    · -- a contraction that reverses membership has a fixed point
      obtain ⟨u, hu, hut⟩ := exists_LI_cons hc hci ht hn
      have hum : ∀ x ∈ (ω : M) ^ (ω : M), LI c u x ∈ (ω : M) ^ (ω : M) := fun x hx =>
          LI_mem hc hu hx
      obtain ⟨x, hx, hfix⟩ := exists_fixed_real (LI c u) (by clear * -; definability) hum
        fun x hx y hy k hk h => by rw [LI_digit (hum x hx) hk, LI_digit (hum y hy) hk, h]
      obtain ⟨h₁, h₂⟩ := htw x hx
      rw [hAn, ← hut x hx, hfix, and_iff_right h₁] at h₂
      exact absurd Iff.rfl h₂
  · obtain ⟨u, hu, hut⟩ := exists_LI_cons hc hci ht hn
    refine hAD.not_wle_compl hM hDC hc hu fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := htw x hx
    rw [hAn, and_iff_right h₁, ← hut x hx] at h₂
    by_cases hxA : x ∈ A <;> by_cases hxu : LI c u x ∈ A <;> simp_all

end IsCut
end ADPlus
