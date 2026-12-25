import ADPlus.Localization

/-!
# `AD` in `L(D, ℝ)`

The remaining part of the manuscript's Lemma `loc`(1). A transitive class that satisfies ZF and
contains all reals of `M` has the same strategies for games on `ω` as `M`, since such a strategy is
coded by a real, and it has the same plays. Hence `AD` passes from `M` to the class (`AD.inner`).

`ADReal.loc_one` collects the results: if `M` satisfies ZF + `AD_ℝ`, then `L(D, ℝ)` satisfies
ZF + `AD` + `DC` for every set `D` of reals.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

/-! ### The finite sequences of natural numbers are countable -/

section enumeration

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma value_eq_of_unique {F x y : M} (h : ⟨x, y⟩ₖ ∈ F) (hu : ∀ y', ⟨x, y'⟩ₖ ∈ F → y' = y) :
    F ‘ x = y := by
  ext z
  simp only [value, mem_sep_iff, mem_sUnion_iff]
  constructor
  · rintro ⟨-, w, hz, hw⟩
    rwa [← hu w hw]
  · intro hz
    exact ⟨⟨y, mem_range_of_kpair_mem h, hz⟩, y, hz, h⟩

/-- Every finite sequence is an initial segment of a play. -/
lemma exists_extension {X n s a : M} (hn : n ∈ (ω : M)) (hs : s ∈ X ^ n) (ha : a ∈ X) :
    ∃ p ∈ X ^ (ω : M), p ↾ n = s := by
  classical
  obtain ⟨p, hp, hpr⟩ := exists_graph (X := (ω : M)) (Y := X) (fun k => if k ∈ n then s ‘ k else a)
    (by
      change ℒₛₑₜ-relation (fun y k : M => y = if k ∈ n then s ‘ k else a)
      simp only [eq_ite_iff]
      clear * -; definability)
    fun k _ => by split_ifs with h <;> [exact value_mem hs h; exact ha]
  refine ⟨p, hp, function_ext (restrict_mem_function hp hn) hs fun k hk y _ hy => ?_⟩
  obtain ⟨-, rfl⟩ := (hpr _ _).1 (kpair_mem_restrict_iff.1 hy).1
  simpa [hk] using kpair_value_mem hs hk

/-- `s` with the value `k` appended. -/
noncomputable def append (s k : M) : M := insert ⟨domain s, k⟩ₖ s

instance append_definable : ℒₛₑₜ-function₂[M] append := by unfold append; definability

/-- There is a sequence `T` of partial functions on `ω` such that `T(n)` takes every sequence of `n`
natural numbers as a value. -/
lemma exists_enumerations {j : M} (hj : IsCoding j) : ∃ T : M,
    (∀ n ∈ (ω : M), ∀ m s s', ⟨m, s⟩ₖ ∈ T ‘ n → ⟨m, s'⟩ₖ ∈ T ‘ n → s = s') ∧
    ∀ n ∈ (ω : M), ∀ p ∈ (ω : M) ^ (ω : M), ∃ m ∈ (ω : M), ⟨m, p ↾ n⟩ₖ ∈ T ‘ n := by
  have hjω : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (j ‘ n) ‘ k ∈ (ω : M) := fun n hn k hk =>
    value_mem (value_mem hj.1 hn) hk
  -- from an enumeration `T` of the sequences of length `n` to one for length `n + 1`
  let P : M := (ω : M) ×ˢ finSeq (ω : M)
  have hstep : ∀ T : M, ∃ T' : M, ∀ p, p ∈ T' ↔ p ∈ P ∧ ∃ m ∈ (ω : M), ∃ k ∈ (ω : M), ∃ s,
      p = ⟨(j ‘ m) ‘ k, append s k⟩ₖ ∧ ⟨m, s⟩ₖ ∈ T := fun T =>
    separation_exists P _ (by clear * -; definability)
  choose next hnext using hstep
  have hdef : ℒₛₑₜ-function₁ next := by
    have : ℒₛₑₜ-relation (fun T' T : M => ∀ p, p ∈ T' ↔ p ∈ P ∧ ∃ m ∈ (ω : M), ∃ k ∈ (ω : M), ∃ s,
        p = ⟨(j ‘ m) ‘ k, append s k⟩ₖ ∧ ⟨m, s⟩ₖ ∈ T) := by clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hnext]
    exact Iff.rfl
  obtain ⟨F, hF, hFr⟩ := exists_graph (X := ℘ P) (Y := ℘ P) next hdef
    fun T _ => mem_power_iff.2 fun p hp => ((hnext T p).1 hp).1
  have hnil : (∅ : M) ∈ finSeq (ω : M) := mem_finSeq_iff.2
    ⟨0, zero_mem_ω, by simpa [zero_def] using mem_function.intro (by simp) (by simp)⟩
  obtain ⟨T, hT, hT0, hTs⟩ := exists_iterate (a := (ω : M) ×ˢ ({∅} : M)) hF
    (mem_power_iff.2 (prod_subset_prod_of_subset (subset_refl _) (by simpa using hnil)))
  have hTs' : ∀ n ∈ (ω : M), T ‘ (succ n) = next (T ‘ n) := fun n hn => by
    rw [hTs n hn, value_eq hF ((hFr _ _).2 ⟨value_mem hT hn, rfl⟩)]
  -- `T(n)` is functional
  have hfun : ∀ n ∈ (ω : M), ∀ m s s', ⟨m, s⟩ₖ ∈ T ‘ n → ⟨m, s'⟩ₖ ∈ T ‘ n → s = s' := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro m s s' hs hs'
      rw [hT0, kpair_mem_iff, mem_singleton_iff] at hs hs'
      rw [hs.2, hs'.2]
    · intro n hn ih m s s' hs hs'
      rw [hTs' n hn, hnext] at hs hs'
      obtain ⟨-, m₁, hm₁, k₁, hk₁, s₁, h₁, hs₁⟩ := hs
      obtain ⟨-, m₂, hm₂, k₂, hk₂, s₂, h₂, hs₂⟩ := hs'
      obtain ⟨e₁, rfl⟩ := kpair_iff.1 h₁
      obtain ⟨e₂, rfl⟩ := kpair_iff.1 h₂
      obtain ⟨rfl, rfl⟩ := hj.2 m₁ hm₁ m₂ hm₂ k₁ hk₁ k₂ hk₂ (e₁.symm.trans e₂)
      rw [ih m₁ s₁ s₂ hs₁ hs₂]
  -- every sequence of length `n` occurs in `T(n)`
  have hsurj : ∀ n ∈ (ω : M), ∀ p ∈ (ω : M) ^ (ω : M), ∃ m ∈ (ω : M), ⟨m, p ↾ n⟩ₖ ∈ T ‘ n := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro p _
      exact ⟨0, zero_mem_ω, by rw [hT0, zero_def, restrict_empty_eq]; simp [← zero_def]⟩
    · intro n hn ih p hp
      obtain ⟨m, hm, h⟩ := ih p hp
      have hk := value_mem hp hn
      have happ : append (p ↾ n) (p ‘ n) = p ↾ (succ n) := by
        rw [append, domain_restrict_of_play hp hn, restrict_succ_eq hp hn]
      refine ⟨_, hjω m hm _ hk, ?_⟩
      rw [hTs' n hn, hnext]
      exact ⟨kpair_mem_iff.2 ⟨hjω m hm _ hk, restrict_mem_finSeq hp (ω_succ_closed hn)⟩,
        m, hm, _, hk, p ↾ n, by rw [happ], h⟩
  exact ⟨T, hfun, hsurj⟩

/-- There is a partial function `e` from `ω` onto the set of finite sequences of natural numbers. -/
lemma exists_enumeration : ∃ e : M, (∀ u s s', ⟨u, s⟩ₖ ∈ e → ⟨u, s'⟩ₖ ∈ e → s = s') ∧
    ∀ s ∈ finSeq (ω : M), ∃ u ∈ (ω : M), ⟨u, s⟩ₖ ∈ e := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  have hjω : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (j ‘ n) ‘ k ∈ (ω : M) := fun n hn k hk =>
    value_mem (value_mem hj.1 hn) hk
  obtain ⟨T, hfun, hsurj⟩ := exists_enumerations hj
  obtain ⟨e, he⟩ := separation_exists ((ω : M) ×ˢ finSeq (ω : M)) (fun p => ∃ n ∈ (ω : M),
    ∃ m ∈ (ω : M), ∃ s, p = ⟨(j ‘ n) ‘ m, s⟩ₖ ∧ ⟨m, s⟩ₖ ∈ T ‘ n) (by clear * -; definability)
  refine ⟨e, fun u s s' hs hs' => ?_, fun s hs => ?_⟩
  · obtain ⟨-, n₁, hn₁, m₁, hm₁, s₁, h₁, hs₁⟩ := (he _).1 hs
    obtain ⟨-, n₂, hn₂, m₂, hm₂, s₂, h₂, hs₂⟩ := (he _).1 hs'
    obtain ⟨e₁, rfl⟩ := kpair_iff.1 h₁
    obtain ⟨e₂, rfl⟩ := kpair_iff.1 h₂
    obtain ⟨rfl, rfl⟩ := hj.2 n₁ hn₁ n₂ hn₂ m₁ hm₁ m₂ hm₂ (e₁.symm.trans e₂)
    exact hfun n₁ hn₁ m₁ s s' hs₁ hs₂
  · obtain ⟨n, hn, hsn⟩ := mem_finSeq_iff.1 hs
    obtain ⟨p, hp, rfl⟩ := exists_extension hn hsn zero_mem_ω
    obtain ⟨m, hm, h⟩ := hsurj n hn p hp
    exact ⟨_, hjω n hn m hm, (he _).2 ⟨kpair_mem_iff.2 ⟨hjω n hn m hm, hs⟩,
      n, hn, m, hm, _, rfl, h⟩⟩

end enumeration

/-! ### Strategies, plays and parity in a transitive class -/

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] lemma val_restrict (R A : Inner K) : (R ↾ A).val = R.val ↾ A.val := by
  refine val_eq_of (fun z => ?_) fun z hz => R.mem_of_mem_val (mem_restrict_iff.1 hz).1
  simp only [mem_restrict_iff]
  constructor
  · rintro ⟨hz, x, hx, y, rfl⟩
    exact ⟨mem_iff.1 hz, x.val, mem_iff.1 hx, y.val, by simp⟩
  · rintro ⟨hz, x, hx, y, h⟩
    have hy : y ∈ K := (of_kpair (h ▸ z.property : (⟨x, y⟩ₖ : M) ∈ K)).2
    exact ⟨mem_iff.2 hz, ⟨x, A.mem_of_mem_val hx⟩, mem_iff.2 hx, ⟨y, hy⟩,
      val_inj.1 (by simpa using h)⟩

lemma mem_ω_iff {n : Inner K} : n ∈ (ω : Inner K) ↔ n.val ∈ (ω : M) := by rw [mem_iff, val_ω]

/-- If `K` contains the reals of `M`, it has the same finite sequences of natural numbers. -/
lemma val_finSeq (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) :
    (finSeq (ω : Inner K)).val = finSeq (ω : M) := by
  refine val_eq_of (fun s => ?_) fun s hs => ?_
  · rw [mem_finSeq_iff, mem_finSeq_iff]
    constructor
    · rintro ⟨n, hn, hs⟩
      exact ⟨n.val, mem_ω_iff.1 hn, by simpa using mem_function_iff'.1 hs⟩
    · rintro ⟨n, hn, hs⟩
      have hnK : n ∈ K := mem_of_mem_val (ω : Inner K) (by simpa using hn)
      exact ⟨⟨n, hnK⟩, mem_ω_iff.2 hn, mem_function_iff'.2 (by simpa using hs)⟩
  · obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 hs
    obtain ⟨p, hp, rfl⟩ := exists_extension hn hs zero_mem_ω
    have hnK : n ∈ K := mem_of_mem_val (ω : Inner K) (by simpa using hn)
    exact val_restrict (⟨p, hreal p hp⟩ : Inner K) ⟨n, hnK⟩ ▸ Inner.property _

/-- **Every strategy for games on `ω` is in `K`**, if `K` contains the reals of `M`. -/
theorem strategy_mem (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {σ : M}
    (hσ : σ ∈ (ω : M) ^ finSeq (ω : M)) : σ ∈ K := by
  classical
  obtain ⟨e, he, hes⟩ := exists_enumeration (M := Inner K)
  have hev : ∀ u s : Inner K, ⟨u, s⟩ₖ ∈ e → e.val ‘ u.val = s.val := fun u s hus => by
    refine value_eq_of_unique (kpair_mem_iff'.1 hus) fun s' hs' => ?_
    have hs'K := (of_kpair (e.mem_of_mem_val hs')).2
    exact congrArg val (he u ⟨s', hs'K⟩ s (kpair_mem_iff'.2 hs') hus)
  -- the real `r` sends the number of a finite sequence `s` to `σ(s)`
  obtain ⟨r, hr, hrr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
    (fun u => if e.val ‘ u ∈ finSeq (ω : M) then σ ‘ (e.val ‘ u) else 0)
    (by
      change ℒₛₑₜ-relation (fun y u : M =>
        y = if e.val ‘ u ∈ finSeq (ω : M) then σ ‘ (e.val ‘ u) else 0)
      simp only [eq_ite_iff]
      clear * -; definability)
    fun u _ => by split_ifs with h <;> [exact value_mem hσ h; exact zero_mem_ω]
  let r' : Inner K := ⟨r, hreal r hr⟩
  have hfs := val_finSeq hreal
  have hrσ : ∀ u s k : Inner K, u ∈ (ω : Inner K) → s ∈ finSeq (ω : Inner K) → ⟨u, s⟩ₖ ∈ e →
      (⟨u, k⟩ₖ ∈ r' ↔ ⟨s.val, k.val⟩ₖ ∈ σ) := fun u s k hu hs hus => by
    have hs' : s.val ∈ finSeq (ω : M) := hfs ▸ mem_iff.1 hs
    rw [kpair_mem_iff', hrr, hev u s hus, ite_eq_left hs']
    constructor
    · rintro ⟨-, h⟩; exact h ▸ kpair_value_mem hσ hs'
    · intro h; exact ⟨mem_ω_iff.1 hu, (value_eq hσ h).symm⟩
  -- `K` recovers `σ` from `r`
  obtain ⟨σ', hσ'⟩ := separation_exists (finSeq (ω : Inner K) ×ˢ (ω : Inner K))
    (fun p => ∃ s k u, p = ⟨s, k⟩ₖ ∧ u ∈ (ω : Inner K) ∧ ⟨u, s⟩ₖ ∈ e ∧ ⟨u, k⟩ₖ ∈ r')
    (by clear * -; definability)
  have hσσ' : σ'.val = σ := by
    refine val_eq_of (fun z => ?_) fun z hz => ?_
    · rw [hσ']
      constructor
      · rintro ⟨hz, s, k, u, rfl, hu, hus, huk⟩
        rw [val_kpair]
        exact (hrσ u s k hu (kpair_mem_iff.1 hz).1 hus).1 huk
      · intro hz
        obtain ⟨s, hs, k, hk, h⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hσ _ hz)
        have hsK : s ∈ (finSeq (ω : Inner K)).val := hfs ▸ hs
        obtain ⟨s, rfl⟩ : ∃ s' : Inner K, s'.val = s := ⟨⟨s, mem_of_mem_val _ hsK⟩, rfl⟩
        have hkK : k ∈ (ω : Inner K).val := by simpa using hk
        obtain ⟨k, rfl⟩ : ∃ k' : Inner K, k'.val = k := ⟨⟨k, mem_of_mem_val _ hkK⟩, rfl⟩
        have hsF : s ∈ finSeq (ω : Inner K) := mem_iff.2 hsK
        obtain ⟨u, hu, hus⟩ := hes s hsF
        have hzsk : z = ⟨s, k⟩ₖ := val_inj.1 (by simpa using h)
        refine ⟨hzsk ▸ kpair_mem_iff.2 ⟨hsF, mem_iff.2 hkK⟩, s, k, u, hzsk, hu, hus, ?_⟩
        exact (hrσ u s k hu hsF hus).2 (h ▸ hz)
    · obtain ⟨s, hs, k, hk, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hσ _ hz)
      have hsK : s ∈ K := mem_of_mem_val (finSeq (ω : Inner K)) (hfs ▸ hs)
      have hkK : k ∈ K := mem_of_mem_val (ω : Inner K) (by simpa using hk)
      simpa using (⟨⟨s, hsK⟩, ⟨k, hkK⟩⟩ₖ : Inner K).property
  exact hσσ' ▸ σ'.property

/-- Parity is absolute. -/
lemma isEvenNat_iff' (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF) {n : Inner K} (hn : n ∈ (ω : Inner K)) :
    IsEvenNat n ↔ IsEvenNat n.val := by
  suffices h : ∀ m ∈ (ω : M), (m ∈ (evens : Inner K).val ↔ m ∈ (evens : M)) by
    rw [← mem_evens_iff, ← mem_evens_iff, mem_iff]
    exact h _ (mem_ω_iff.1 hn)
  apply naturalNumber_induction
  · clear * -; definability
  · have h₁ : (0 : Inner K) ∈ (evens : Inner K) := mem_evens_iff.2 (isEvenNat_zero' hKZF)
    exact iff_of_true (by simpa using mem_iff.1 h₁) (mem_evens_iff.2 (isEvenNat_zero' hM))
  · intro m hm ih
    have hmK : m ∈ (ω : Inner K).val := by simpa using hm
    obtain ⟨m, rfl⟩ : ∃ m' : Inner K, m'.val = m := ⟨⟨m, mem_of_mem_val _ hmK⟩, rfl⟩
    have h₁ := isEvenNat_succ hKZF (isOmega_iff.2 rfl) (mem_iff.2 hmK : m ∈ (ω : Inner K))
      (isSucc_iff.2 rfl)
    have h₂ := isEvenNat_succ hM (isOmega_iff.2 rfl) hm (isSucc_iff.2 rfl)
    rw [← val_succ, ← mem_iff, mem_evens_iff, mem_evens_iff, h₁, val_succ, h₂]
    rw [← mem_iff, mem_evens_iff, mem_evens_iff] at ih
    exact not_congr ih

lemma followsAt_iff' {σ p n : Inner K} : FollowsAt σ p n ↔ FollowsAt σ.val p.val n.val := by
  rw [followsAt_iff, followsAt_iff]
  simp only [kpair_mem_iff', val_restrict]
  exact ⟨fun ⟨y, h⟩ => ⟨y.val, h⟩,
    fun ⟨y, h⟩ => ⟨⟨y, (of_kpair (p.mem_of_mem_val h.2)).2⟩, h⟩⟩

lemma isPlay_iff' {p : Inner K} : IsPlay p (ω : Inner K) ↔ IsPlay p.val (ω : M) := by
  rw [isPlay_iff, isPlay_iff, mem_function_iff', val_ω]

end Inner

/-- **`AD` passes to transitive classes with the same reals.** -/
theorem AD.inner {K : Set M} [IsTransClass K] (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hreal : ∀ x R : M, IsReals R → x ε R → x ∈ K) (h : AD M) : AD (Inner K) := by
  intro w hw A hA
  have : Nonempty (Inner K) := ⟨w⟩
  have : Nonempty M := ⟨w.val⟩
  have := ToFoundation.models_ZF hM
  have := ToFoundation.models_ZF hKZF
  have hreal' : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K := fun x hx => hreal x _ (isReals_iff.2 rfl) hx
  obtain rfl := isOmega_iff.1 hw
  -- a strategy `σ` of `M`, as an element of `K`
  have hstr : ∀ σ : M, IsStrategy σ (ω : M) → ∃ σ' : Inner K, σ'.val = σ ∧
      IsStrategy σ' (ω : Inner K) := fun σ hσ => by
    have hσ' := isStrategy_iff.1 hσ
    refine ⟨⟨σ, Inner.strategy_mem hreal' hσ'⟩, rfl,
      isStrategy_iff.2 (Inner.mem_function_iff'.2 ?_)⟩
    simpa [Inner.val_finSeq hreal'] using hσ'
  -- the plays following a strategy are the same
  have hfol : ∀ (σ p : Inner K) (n : M), n ∈ (ω : M) → ∃ n' ∈ (ω : Inner K), n'.val = n ∧
      (IsEvenNat n' ↔ IsEvenNat n) ∧ (FollowsAt σ p n' → FollowsAt σ.val p.val n) :=
    fun σ p n hn => by
      have hnK : n ∈ (ω : Inner K).val := by simpa using hn
      refine ⟨⟨n, Inner.mem_of_mem_val _ hnK⟩, Inner.mem_iff.2 hnK, rfl, ?_, Inner.followsAt_iff'.1⟩
      exact Inner.isEvenNat_iff' hM hKZF (Inner.mem_iff.2 hnK)
  have hA' : ∀ p, p ε A.val → IsPlay p (ω : M) := fun p hp =>
    Inner.isPlay_iff'.1 (hA ⟨p, A.mem_of_mem_val hp⟩ (Inner.mem_iff.2 hp))
  rcases h ω (isOmega_iff.2 rfl) A.val hA' with ⟨σ, hσ, hwin⟩ | ⟨σ, hσ, hwin⟩
  · obtain ⟨σ, rfl, hσ'⟩ := hstr σ hσ
    refine .inl ⟨σ, hσ', fun p hp hf => Inner.mem_iff.2 (hwin p.val (Inner.isPlay_iff'.1 hp) ?_)⟩
    intro w n hw hn hev
    obtain rfl := isOmega_iff.1 hw
    obtain ⟨n', hn', -, he, hF⟩ := hfol σ p n hn
    exact hF (hf ω n' (isOmega_iff.2 rfl) hn' (he.2 hev))
  · obtain ⟨σ, rfl, hσ'⟩ := hstr σ hσ
    refine .inr ⟨σ, hσ', fun p hp hf hpA =>
      hwin p.val (Inner.isPlay_iff'.1 hp) ?_ (Inner.mem_iff.1 hpA)⟩
    intro w n hw hn hodd
    obtain rfl := isOmega_iff.1 hw
    obtain ⟨n', hn', -, he, hF⟩ := hfol σ p n hn
    exact hF (hf ω n' (isOmega_iff.2 rfl) hn' fun h => hodd (he.1 h))

/-- **`L(D, ℝ)` satisfies `AD`**, in every model of ZF + `AD`. -/
theorem LReal.ad (hM : M ⊨ ZF) (h : AD M) {D R : M} (hR : IsReals R) : AD (LReal D R) := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  refine h.inner hM (LReal.models_ZF hM D R) fun x R' hR' hx => ?_
  obtain rfl := isReals_iff.1 hR
  obtain rfl := isReals_iff.1 hR'
  exact (inLReal_right D _).of_mem hx

/-- **Lemma `loc`(1) of the manuscript**: if `M` satisfies ZF + `AD_ℝ`, then `L(D, ℝ)` satisfies
ZF + `AD` + `DC` for every set `D` of reals. -/
theorem ADReal.loc_one (hM : M ⊨ ZF) (h : ADReal M) {D R : M} (hR : IsReals R) (hD : Sub D R) :
    LReal D R ⊨ ZF ∧ AD (LReal D R) ∧ DC (LReal D R) :=
  ⟨LReal.models_ZF hM D R, LReal.ad hM (h.ad hM) hR, h.lReal_dc hM hR hD⟩

end ADPlus
