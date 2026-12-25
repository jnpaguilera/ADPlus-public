import ADPlus.LocalSteps

/-!
# The local step of Woodin's theorem

`IsLocal.inter_mem_IB`: in the situation `IsLocal p X A j c f Y` the set `A ∩ X` belongs to
`IB p X`. So `A ∩ X` is obtained from the basic subsets of `X` by complements and unions of families
that are definable from `p` and ordinals.

*Proof.* Let `Â` be the union of all sets `cond s t k` such that for comeagerly many `h ⊇ s` the
finite sequence `t` is a deciding sequence for `h`. For `x ∈ X` one builds sequences `h ⊇ s` and
`r ⊇ t` that meet all relevant dense sets and satisfy `x ∈ cond h r k` for all `k`
(`exists_generic`). Then the real decided along `r` is `x`, and since `r` meets the dense sets
chosen for `h`, `x ∈ A` iff a deciding sequence for `h` is an initial segment of `r` iff `x ∈ Â`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The section of `Z` at `m`. -/
noncomputable def fiber (S Z m : M) : M := {h ∈ S ; ⟨m, h⟩ₖ ∈ Z}

lemma mem_fiber_iff {S Z m h : M} : h ∈ fiber S Z m ↔ h ∈ S ∧ ⟨m, h⟩ₖ ∈ Z := by simp [fiber]

instance fiber.definable : ℒₛₑₜ-function₃[M] fiber := by
  have : ℒₛₑₜ-relation₄[M] (fun y S Z m => ∀ h, h ∈ y ↔ h ∈ S ∧ ⟨m, h⟩ₖ ∈ Z) := by definability
  exact this.of_iff fun v => by rw [mem_ext_iff]; simp only [mem_fiber_iff]; exact Iff.rfl

/-- Comeagerly many sequences decide all sets of a countable family. -/
theorem AD.comOn_decides_family (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {Y I : M}
    (hY : IsAlphabet Y)
    (hI : ∃ e : M, IsEnum e I) (W : M → M) (hW : ℒₛₑₜ-function₁ W) {C : M}
    (hC : ∀ h ∈ Y ^ (ω : M), (∀ i ∈ I, Decides Y (W i) h) → h ∈ C) : ComOn Y ∅ C := by
  obtain ⟨κ, hκ, hκi⟩ := exists_code_of_countable hI
  obtain ⟨Z, hZ⟩ := separation_exists ((ω : M) ×ˢ (Y ^ (ω : M)))
      (fun z => ∀ i ∈ I, κ ‘ i = kpair.π₁ z →
    Decides Y (W i) (kpair.π₂ z)) (by clear * - hW; definability)
  have hZ' : ∀ m h, ⟨m, h⟩ₖ ∈ Z ↔ (m ∈ (ω : M) ∧ h ∈ Y ^ (ω : M)) ∧ ∀ i ∈ I, κ ‘ i = m →
      Decides Y (W i) h := fun m h => by
    rw [hZ]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ComOn.inter hDC hY (fiber (Y ^ (ω : M)) Z) (by clear * -; definability) (fun m hm => ?_)
      fun h hh h' => hC h hh fun i hi =>
    ((hZ' _ _).1 (mem_fiber_iff.1 (h' _ (value_mem hκ hi))).2).2 i hi rfl
  by_cases hex : ∃ i ∈ I, κ ‘ i = m
  · obtain ⟨i, hi, rfl⟩ := hex
    refine hAD.comOn_decides hM hDC hY (W i) fun h hh h' =>
        mem_fiber_iff.2 ⟨hh, (hZ' _ _).2 ⟨⟨hm, hh⟩, fun i' hi' he => ?_⟩⟩
    rwa [hκi _ hi' _ hi he]
  · exact .of_forall fun h hh => mem_fiber_iff.2 ⟨hh,
      (hZ' _ _).2 ⟨⟨hm, hh⟩, fun i hi he => absurd ⟨i, hi, he⟩ hex⟩⟩

namespace IsLocal

variable {p X A j c f Y : M} (h : IsLocal p X A j c f Y)

/-- `g` decides all the sets that occur in the construction. -/
def DecidesAll (u Y g : M) : Prop := (∀ z ∈ (ω : M) ×ˢ finSeq (ω : M),
    Decides Y (denseSet u (kpair.π₁ z) (kpair.π₂ z)) g) ∧
  ∀ t ∈ finSeq (ω : M), Decides Y (truthSet u t) g

instance DecidesAll.definable : ℒₛₑₜ-relation₃[M] DecidesAll := by
  have : KDef₃ (∅ : Set M) (DecidesAll : M → M → M → Prop) := by unfold DecidesAll; kdefinability
  exact KDef.definable this

include h

lemma exists_dense_family (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) : ∃ D : M,
    (∀ n ∈ (ω : M), ∀ q ∈ finSeq Y, ∃ d ∈ finSeq Y, q ⊆ d ∧ ⟨n, d⟩ₖ ∈ D) ∧
    ∀ g ∈ Y ^ (ω : M), (∀ n ∈ (ω : M), ∃ d ∈ finSeq Y, d ⊆ g ∧ ⟨n, d⟩ₖ ∈ D) →
      DecidesAll ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ Y g := by
  generalize (⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ : M) = u
  obtain ⟨C, hC⟩ := separation_exists (Y ^ (ω : M)) (DecidesAll u Y) (by definability)
  obtain ⟨C₁, hC₁⟩ := separation_exists (Y ^ (ω : M)) (fun g => ∀ z ∈ (ω : M) ×ˢ finSeq (ω : M),
    Decides Y (denseSet u (kpair.π₁ z) (kpair.π₂ z)) g) (by clear * -; definability)
  obtain ⟨C₂, hC₂⟩ := separation_exists (Y ^ (ω : M))
      (fun g => ∀ t ∈ finSeq (ω : M), Decides Y (truthSet u t) g)
    (by clear * -; definability)
  have h₁ : ComOn Y ∅ C₁ := hAD.comOn_decides_family hM hDC h.alpha (exists_isEnum_prod ⟨_,
      isEnum_omega⟩ exists_enumeration)
    (fun z => denseSet u (kpair.π₁ z) (kpair.π₂ z)) (by clear * -; definability) fun g hg h' =>
        (hC₁ g).2 ⟨hg, h'⟩
  have h₂ : ComOn Y ∅ C₂ := hAD.comOn_decides_family hM hDC h.alpha exists_enumeration
    (fun t => truthSet u t) (by clear * -; definability) fun g hg h' => (hC₂ g).2 ⟨hg, h'⟩
  obtain ⟨D, hD₁, hD₂⟩ : ComOn Y ∅ C := ComOn.of_both hDC h.alpha h₁ h₂ fun g hg h₁ h₂ =>
    (hC g).2 ⟨hg, ((hC₁ g).1 h₁).2, ((hC₂ g).1 h₂).2⟩
  have hem : ∀ q : M, ∅ ⊆ q := fun q z hz => absurd hz not_mem_empty
  exact ⟨D, fun n hn q hq => hD₁ n hn q hq (hem q), fun g hg h' =>
      ((hC g).1 (hD₂ g hg (hem g) h')).2⟩

/-- The condition `z' = ⟨s', ⟨t', k'⟩⟩` meets the `n`-th demand for the point `x`. -/
def Demand (v D x n z : M) : Prop :=
  (∃ t₀ ∈ finSeq (ω : M), t₀ ⊆ kpair.π₁ (kpair.π₂ z) ∧
    ComOn (kpair.π₂ (kpair.π₂ v)) (kpair.π₁ z) (denseSet v n t₀)) ∧
  (∀ y ∈ cond (kpair.π₁ z) (kpair.π₁ (kpair.π₂ z)) (kpair.π₂ (kpair.π₂ z)), y ‘ n = x ‘ n) ∧
  ∃ d ∈ finSeq (kpair.π₂ (kpair.π₂ v)), d ⊆ kpair.π₁ z ∧ ⟨n, d⟩ₖ ∈ D

omit h in
lemma demand_definable (v D x : M) : ℒₛₑₜ-relation (Demand v D x) := by
  have : KDef₂ (Set.univ : Set M) (Demand v D x) := by
    have h₁ : KElem (Set.univ : Set M) v := .of_mem trivial
    have h₂ : KElem (Set.univ : Set M) D := .of_mem trivial
    have h₃ : KElem (Set.univ : Set M) x := .of_mem trivial
    unfold Demand
    refine .and ?_ (.and ?_ ?_)
    · kdefinability
    · kdefinability
    · kdefinability
  exact KDef.definable this

/-- One extension that meets the `n`-th demand. -/
lemma demand_step (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {D : M}
    (hD : ∀ n ∈ (ω : M), ∀ q ∈ finSeq Y, ∃ d ∈ finSeq Y, q ⊆ d ∧ ⟨n, d⟩ₖ ∈ D) {s t k x n : M}
        (hv : Valid Y s t k)
    (hx : x ∈ cond s t k) (hn : n ∈ (ω : M)) : ∃ s' t' k', Valid Y s' t' k' ∧ x ∈ cond s' t' k' ∧
        s ⊆ s' ∧ t ⊆ t' ∧
      k ∈ k' ∧ Demand ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ D x n ⟨s', ⟨t', k'⟩ₖ⟩ₖ := by
  obtain ⟨s₁, hs₁, t₁, ht₁, k₁, hss₁, htt₁, hv₁, hx₁, hcom⟩ := h.dense_step hM hAD hDC hv hx hn
  obtain ⟨s₂, hs₂, t₂, hss₂, htt₂, hv₂, hx₂, hdig⟩ := h.digit_step hv₁ hx₁ hn
  obtain ⟨d, hd, hsd, hdD⟩ := hD n hn s₂ hs₂
  obtain ⟨hv₃, hc₃⟩ := hv₂.extend hd hsd
  have hkk : k ∈ succ k₁ := by
    have := domain_mono htt₁
    rw [domain_eq_of_mem_function hv.2.2.1, domain_eq_of_mem_function hv₁.2.2.1] at this
    exact this k (by simp)
  refine ⟨d, t₂, succ k₁, hv₃, hc₃.symm ▸ hx₂, subset_trans hss₁ (subset_trans hss₂ hsd),
      subset_trans htt₁ htt₂, hkk,
    ⟨t₁, ht₁, by simpa using htt₂, ?_⟩, fun y hy => ?_, d, by simpa using hd, by simp, hdD⟩
  · simpa using hcom.mono_left (subset_trans hss₂ hsd)
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair, hc₃] at hy
    exact (mem_basicSet_iff.1 (hdig y hy)).2

/-- A descending sequence of conditions that meets all demands. -/
lemma exists_descent (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {D : M}
    (hD : ∀ n ∈ (ω : M), ∀ q ∈ finSeq Y, ∃ d ∈ finSeq Y, q ⊆ d ∧ ⟨n, d⟩ₖ ∈ D) {s t k x : M}
        (hv : Valid Y s t k)
    (hx : x ∈ cond s t k) : ∃ S ∈ finSeq Y ^ (ω : M), ∃ T ∈ finSeq (ω : M) ^ (ω : M), ∃ K : M,
        S ‘ 0 = s ∧ T ‘ 0 = t ∧
      (∀ n ∈ (ω : M), Valid Y (S ‘ n) (T ‘ n) (K ‘ n) ∧ x ∈ cond (S ‘ n) (T ‘ n) (K ‘ n)) ∧
      ∀ n ∈ (ω : M), S ‘ n ⊆ S ‘ (succ n) ∧ T ‘ n ⊆ T ‘ (succ n) ∧ K ‘ n ∈ K ‘ (succ n) ∧
        Demand ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ D x n ⟨S ‘ (succ n), ⟨T ‘ (succ n), K ‘ (succ n)⟩ₖ⟩ₖ := by
  obtain ⟨P, hP⟩ := separation_exists (finSeq Y ×ˢ (finSeq (ω : M) ×ˢ (ω : M))) (fun z =>
    Valid Y (kpair.π₁ z) (kpair.π₁ (kpair.π₂ z)) (kpair.π₂ (kpair.π₂ z)) ∧
      x ∈ cond (kpair.π₁ z) (kpair.π₁ (kpair.π₂ z)) (kpair.π₂ (kpair.π₂ z)))
          (by clear * -; definability)
  have hP' : ∀ s t k, ⟨s, ⟨t, k⟩ₖ⟩ₖ ∈ P ↔ Valid Y s t k ∧ x ∈ cond s t k := fun s t k => by
    rw [hP]
    simp only [kpair.π₁_kpair, kpair.π₂_kpair, kpair_mem_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, mem_finSeq_iff.2 ⟨_, ω_succ_closed h.1.2.1, h.1.2.2.1⟩,
        h.1.2.1⟩, h⟩⟩
  have hPe : ∃ e : M, IsEnum e P := by
    obtain ⟨e, he₁, he₂⟩ := exists_isEnum_prod h.alpha.enum
      (exists_isEnum_prod (exists_enumeration (M := M)) ⟨_, isEnum_omega⟩)
    exact ⟨e, he₁, fun a ha => he₂ a ((hP a).1 ha).1⟩
  obtain ⟨G, hG, hG0, hGs⟩ := exists_generic_sequence hPe ((hP' s t k).2 ⟨hv, hx⟩)
    (fun z z' => kpair.π₁ z ⊆ kpair.π₁ z' ∧ kpair.π₁ (kpair.π₂ z) ⊆ kpair.π₁ (kpair.π₂ z') ∧
      kpair.π₂ (kpair.π₂ z) ∈ kpair.π₂ (kpair.π₂ z')) (Demand ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ D x)
          (by clear * -; definability)
    (demand_definable _ _ _) fun n hn z hz => by
      obtain ⟨s, -, z', hz', rfl⟩ := mem_prod_iff.1 ((hP z).1 hz).1
      obtain ⟨t, -, k, -, rfl⟩ := mem_prod_iff.1 hz'
      obtain ⟨hv, hx⟩ := (hP' _ _ _).1 hz
      obtain ⟨s', t', k', hv', hx', h₁, h₂, h₃, h₄⟩ := h.demand_step hM hAD hDC hD hv hx hn
      exact ⟨_, (hP' _ _ _).2 ⟨hv', hx'⟩, ⟨by simpa using h₁, by simpa using h₂,
          by simpa using h₃⟩, h₄⟩
  obtain ⟨S, hS, hSr⟩ := exists_graph (X := (ω : M)) (Y := finSeq Y) (fun n => kpair.π₁ (G ‘ n))
      (by clear * -; definability)
    fun n hn => by
      obtain ⟨s, hs, z', -, e⟩ := mem_prod_iff.1 ((hP _).1 (value_mem hG hn)).1
      rw [e]; simpa using hs
  obtain ⟨T, hT, hTr⟩ := exists_graph (X := (ω : M)) (Y := finSeq (ω : M))
      (fun n => kpair.π₁ (kpair.π₂ (G ‘ n)))
    (by clear * -; definability) fun n hn => by
      obtain ⟨s, -, z', hz', e⟩ := mem_prod_iff.1 ((hP _).1 (value_mem hG hn)).1
      obtain ⟨t, ht, k, -, rfl⟩ := mem_prod_iff.1 hz'
      rw [e]; simpa using ht
  obtain ⟨K, hK⟩ := exists_graph' (ω : M) (fun n => kpair.π₂ (kpair.π₂ (G ‘ n)))
      (by clear * -; definability)
  have hSv : ∀ n ∈ (ω : M), S ‘ n = kpair.π₁ (G ‘ n) := fun n hn =>
      value_eq hS ((hSr _ _).2 ⟨hn, rfl⟩)
  have hTv : ∀ n ∈ (ω : M), T ‘ n = kpair.π₁ (kpair.π₂ (G ‘ n)) := fun n hn =>
      value_eq hT ((hTr _ _).2 ⟨hn, rfl⟩)
  have heta : ∀ n ∈ (ω : M), G ‘ n = ⟨S ‘ n, ⟨T ‘ n, K ‘ n⟩ₖ⟩ₖ := fun n hn => by
    obtain ⟨s, -, z', hz', e⟩ := mem_prod_iff.1 ((hP _).1 (value_mem hG hn)).1
    obtain ⟨t, -, k, -, rfl⟩ := mem_prod_iff.1 hz'
    rw [hSv n hn, hTv n hn, hK n hn, e]; simp
  refine ⟨S, hS, T, hT, K, by rw [hSv 0 zero_mem_ω, hG0]; simp,
      by rw [hTv 0 zero_mem_ω, hG0]; simp, fun n hn => ?_,
    fun n hn => ?_⟩
  · have := value_mem hG hn
    rw [heta n hn] at this
    exact (hP' _ _ _).1 this
  · obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hGs n hn
    have hsn := ω_succ_closed hn
    rw [heta _ hsn] at h₄
    rw [hSv n hn, hSv _ hsn, hTv n hn, hTv _ hsn, hK n hn, hK _ hsn] at *
    exact ⟨h₁, h₂, h₃, h₄⟩

/-- **The generic pair.** -/
theorem exists_generic (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {s t k x : M}
    (hv : Valid Y s t k)
    (hx : x ∈ cond s t k) : ∃ g ∈ Y ^ (ω : M), ∃ r ∈ (ω : M) ^ (ω : M), s ⊆ g ∧ t ⊆ r ∧
      DecidesAll ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ Y g ∧ MeetsAll j c (f ‘ (codeReal j g)) r ∧
          wGen j (codeReal j g) r = x ∧
      ∀ l ∈ (ω : M), x ∈ cond g r l := by
  have hxR := h.hXR x (IB.sub (h.cond_mem_IB hv) x hx)
  obtain ⟨D, hD, hDd⟩ := h.exists_dense_family hM hAD hDC
  obtain ⟨S, hS, T, hT, K, hS0, hT0, hval, hstep⟩ := h.exists_descent hM hAD hDC hD hv hx
  obtain ⟨g, hg, hSg⟩ := exists_limit h.alpha.nonempty hS fun n hn => (hstep n hn).1
  obtain ⟨r, hr, hTr⟩ := exists_real_of_seq hT fun n hn => (hstep n hn).2.1
  have hcond : ∀ n ∈ (ω : M), cond g r (K ‘ n) = cond (S ‘ n) (T ‘ n) (K ‘ n) := fun n hn =>
    ((hval n hn).1.cond_ext (IsFunction.of_mem hg) (hSg n hn) (.inr hr) (IsFunction.of_mem hr)
        (hTr n hn) _ (by simp)).1
  -- the lengths are unbounded
  have hlen : ∀ n ∈ (ω : M), n ⊆ K ‘ n := by
    apply naturalNumber_induction
    · clear * -; definability
    · exact fun z hz => absurd hz not_mem_empty
    · intro n hn ih z hz
      have := IsOrdinal.nat (hval _ (ω_succ_closed hn)).1.2.1
      have := IsOrdinal.nat (hval _ hn).1.2.1
      have := IsOrdinal.nat hn
      have h₃ := (hstep n hn).2.2.1
      have h₄ : n ∈ K ‘ (succ n) := by
        rcases IsOrdinal.subset_iff.1 ih with h' | h'
        · exact (congrArg (· ∈ K ‘ (succ n)) h').mpr h₃
        · exact IsOrdinal.toIsTransitive.transitive _ h₃ _ h'
      rcases mem_succ_iff.1 hz with rfl | hz
      exacts [h₄, IsOrdinal.toIsTransitive.transitive _ h₄ _ hz]
  have hxl : ∀ l ∈ (ω : M), x ∈ cond g r l := fun l hl => by
    have h₁ := cond_anti (s := g) (.inr hr : FinInf r) _ (hval _ (ω_succ_closed hl)).1.2.1 l
      (mem_succ_iff.2 (.inr (hlen _ (ω_succ_closed hl) l (by simp))))
    exact h₁ x (hcond _ (ω_succ_closed hl) ▸ (hval _ (ω_succ_closed hl)).2)
  have hdec := hDd g hg fun n hn => by
    obtain ⟨d, hd, hdS, hdD⟩ := (hstep n hn).2.2.2.2.2
    exact ⟨d, by simpa using hd, subset_trans (by simpa using hdS) (hSg _ (ω_succ_closed hn)), hdD⟩
  refine ⟨g, hg, r, hr, hS0 ▸ hSg 0 zero_mem_ω, hT0 ▸ hTr 0 zero_mem_ω, hdec, fun n hn => ?_, ?_,
      hxl⟩
  · obtain ⟨t₀, ht₀, htT, hcom⟩ := (hstep n hn).2.2.2.1
    have hsn := ω_succ_closed hn
    have h₁ := hdec.1 ⟨n, t₀⟩ₖ (kpair_mem_iff.2 ⟨hn, ht₀⟩)
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h₁ hcom htT
    have h₂ := (mem_denseSet_iff.1 (h₁.2 ⟨_, value_mem hS hsn, hSg _ hsn, hcom⟩)).2
    simp only [chosen, kpair.π₁_kpair, kpair.π₂_kpair] at h₂
    exact ⟨t₀, ht₀, subset_trans htT (hTr _ hsn), h₂⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (mem_wGen_iff.1 hz).1
      obtain ⟨-, l, hl, h'⟩ := (mem_wGen_codeReal h.coding hr).1 hz
      rw [← h' x (hxl l hl)]
      exact kpair_value_mem hxR hn
    · intro hz
      obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hxR z hz)
      have hsn := ω_succ_closed hn
      have h₁ := (hstep n hn).2.2.2.2.1
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h₁
      refine (mem_wGen_codeReal h.coding hr).2 ⟨⟨hn, hm⟩, _, (hval _ hsn).1.2.1, fun y hy => ?_⟩
      rw [h₁ y (hcond _ hsn ▸ hy), value_eq hxR hz]

/-- The family of all conditions that force the second sequence to be a deciding sequence. -/
lemma exists_truth_family : ∃ E ∈ OD p, ∀ C, C ∈ E ↔ C ∈ ℘ X ∧ ∃ s ∈ finSeq Y,
    ∃ t ∈ finSeq (ω : M), ∃ k, Valid Y s t k ∧
      ComOn Y s (truthSet ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ t) ∧ C = cond s t k := by
  have hK := OD.isDefClosed p
  have hYp : Y ∈ OD p := (of_kpair_OD (of_kpair_OD h.param).2).2
  have h₁ : KElem (OD p) (⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ : M) := .of_mem h.param
  have h₂ : KElem (OD p) Y := .of_mem hYp
  have hPX : ℘ X ∈ OD p := by
    have := hK.fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability) (v := ![X])
        (by simpa using h.hX)
    simpa using this
  refine hK.sep_mem ?_ hPX
  generalize (⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ : M) = u at h₁ ⊢
  clear * - h₁ h₂
  kdefinability

/-- The condition that stands for `X` itself. -/
lemma exists_start {x : M} (hx : x ∈ X) : ∃ s t, Valid Y s t 0 ∧ x ∈ cond s t 0 := by
  have hXY : X ∈ Y := (h.hY X).2 ⟨IB.whole h.hX, ne_empty_iff.2 ⟨x, hx⟩⟩
  obtain ⟨hs, hsd⟩ := append_fs (empty_mem_finSeq Y) hXY
  obtain ⟨ht, htd⟩ := append_fs (empty_mem_finSeq (ω : M)) zero_mem_ω
  have hd : domain (∅ : M) = 0 := by rw [domain_empty, zero_def]
  have hsv : (append ∅ X) ‘ 0 = X := by
    have := append_value (fs_dom (empty_mem_finSeq Y)).2 hXY
    rwa [hd] at this
  have htv : (append (∅ : M) 0) ‘ 0 = 0 := by
    have := append_value (fs_dom (empty_mem_finSeq (ω : M))).2 zero_mem_ω
    rwa [hd] at this
  have hv : Valid Y (append ∅ X) (append ∅ 0) 0 := by
    refine ⟨hs, zero_mem_ω, ?_, fun i hi => ?_⟩
    · have := (fs_dom ht).2
      rwa [htd, hd] at this
    · rcases mem_succ_iff.1 hi with rfl | hi
      · rw [htv, hsd, hd]; simp
      · exact absurd hi not_mem_empty
  refine ⟨_, _, hv, ?_⟩
  rw [cond, (acc_spec hv.finInf).2.1, htv, hsv]; exact hx

omit h in
/-- An initial segment of a generic pair is a condition. -/
lemma exists_initial {g r q d k : M} (hg : g ∈ Y ^ (ω : M)) (hr : r ∈ (ω : M) ^ (ω : M))
    (hq : q ∈ finSeq Y) (hqg : q ⊆ g)
    (hk : k ∈ (ω : M)) (hd : d ∈ (ω : M) ^ succ k) (hdr : d ⊆ r) :
    ∃ s ∈ finSeq Y, q ⊆ s ∧ Valid Y s d k ∧ cond s d k = cond g r k := by
  obtain ⟨m, hm, hmb⟩ := exists_range_bound (ω_succ_closed hk) d hd
  obtain ⟨N, hN, h₁, h₂⟩ := exists_nat_max (fs_dom hq).1 hm
  have hs := restrict_mem_finSeq hg hN
  have hsd := domain_restrict_of_play hg hN
  have hv : Valid Y (g ↾ N) d k := ⟨hs, hk, hd, fun i hi => by rw [hsd]; exact h₂ _ (hmb i hi)⟩
  exact ⟨_, hs, sub_of_dom (IsFunction.of_mem hg) hqg (restrict_subset _ _)
      (IsFunction.of_mem (fs_dom hq).2) (hsd.symm ▸ h₁),
    hv, ((hv.cond_ext (IsFunction.of_mem hg) (restrict_subset _ _) (.inr hr) (IsFunction.of_mem hr)
        hdr k (by simp)).1).symm⟩

/-- **The local step of Woodin's theorem.** -/
theorem inter_mem_IB (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) : A ∩ X ∈ IB p X := by
  obtain ⟨E, hEp, hE⟩ := h.exists_truth_family
  have hEI : ∀ C ∈ E, C ∈ IB p X := fun C hC => by
    obtain ⟨-, s', -, t', -, k', hv', -, rfl⟩ := (hE C).1 hC
    exact h.cond_mem_IB hv'
  have hU := IB.sUnion h.hX hEp hEI
  suffices A ∩ X = ⋃ˢ E by rw [this]; exact hU
  ext x
  constructor
  · intro hxA
    obtain ⟨hxA, hxX⟩ := mem_inter_iff.1 hxA
    obtain ⟨s, t, hv, hxc⟩ := h.exists_start hxX
    obtain ⟨g, hg, r, hr, -, -, hdec, hmeet, hgen, hxl⟩ := h.exists_generic hM hAD hDC hv hxc
    obtain ⟨-, -, hne, hiff⟩ := h.code _ (codeReal_spec (h := g) h.coding).1
    obtain ⟨d, hd, hdr, hdT⟩ := (hiff r hr hmeet).1 (hgen.symm ▸ hxA)
    obtain ⟨q, hq, hqg, hcom⟩ := (hdec.2 d hd).1 (mem_truthSet_iff.2 ⟨by simpa using hg,
        by simpa [chosen] using hdT⟩)
    obtain ⟨hdd, hdf⟩ := fs_dom hd
    rcases zero_or_succ _ hdd with h0 | ⟨k, hk, he⟩
    · refine absurd ?_ hne
      have : d = ∅ := by
        ext z
        refine iff_of_false (fun hz => ?_) not_mem_empty
        obtain ⟨i, hi, -⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hdf z hz)
        rw [h0] at hi; exact not_mem_empty hi
      rwa [this] at hdT
    rw [he] at hdf
    obtain ⟨s', hs', hqs, hv', hc⟩ := exists_initial hg hr hq hqg hk hdf hdr
    have hx' : x ∈ cond s' d k := hc.symm ▸ hxl k hk
    exact mem_sUnion_iff.2 ⟨_, (hE _).2 ⟨mem_power_iff.2 (IB.sub (h.cond_mem_IB hv')), s', hs', d,
        hd, k, hv',
      hcom.mono_left hqs, rfl⟩, hx'⟩
  · intro hx
    refine mem_inter_iff.2 ⟨?_, IB.sub hU x hx⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.1 hx
    obtain ⟨-, s, hs, t, ht, k, hv, hcom, rfl⟩ := (hE C).1 hC
    obtain ⟨g, hg, r, hr, hsg, htr, hdec, hmeet, hgen, -⟩ := h.exists_generic hM hAD hDC hv hxC
    have h₁ := (mem_truthSet_iff.1 ((hdec.2 t ht).2 ⟨s, hs, hsg, hcom⟩)).2
    simp only [chosen, kpair.π₁_kpair, kpair.π₂_kpair] at h₁
    have h₂ := ((h.code _ (codeReal_spec (h := g) h.coding).1).2.2.2 r hr hmeet).2 ⟨t, ht, htr, h₁⟩
    rwa [hgen] at h₂

end IsLocal

end ADPlus
