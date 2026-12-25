import ADPlus.Evaluation

/-!
# There are no flip families under `AD`

A *flip family* is a set `F` of subsets of `ω` such that changing the membership of a single number
in a set always changes the membership of the set in `F`. In a model of `AD` there is none
(`AD.not_isFlipFamily`). This is usually derived from the property of Baire. We use a game directly.

Two players alternately extend a position `⟨n, a⟩`, which decides the intersection `a` with `n` of
the set under construction. The first player to break the rule loses; otherwise player I wins if the
resulting set is in `F`. Given a strategy of one player, let the opponent play on two boards,
copying on each board the moves made on the other one, with the membership of one fixed number
reversed. The two resulting sets differ in exactly this number, but both runs are won by the same
player.

The two runs are obtained as a fixed point (`exists_fixed_real`): if the `k`th digit of `H(x)`
depends only on the first `k` digits of `x`, then `H(x) = x` for some real `x`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Fixed points -/

/-- **A fixed-point lemma.** If the `k`th digit of `H(x)` depends only on the first `k` digits of
`x`, then some real `x` satisfies `H(x) = x`. -/
theorem exists_fixed_real (H : M → M) (hH : ℒₛₑₜ-function₁ H)
    (hmem : ∀ x ∈ (ω : M) ^ (ω : M), H x ∈ (ω : M) ^ (ω : M))
    (hdep : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ∀ k ∈ (ω : M), x ↾ k = y ↾ k →
      (H x) ‘ k = (H y) ‘ k) : ∃ x ∈ (ω : M) ^ (ω : M), H x = x := by
  classical
  -- a finite sequence, extended by zeros
  let ext : M → M := fun t => {p ∈ (ω : M) ×ˢ (ω : M) ; p ∈ t ∨ ∃ k, k ∉ domain t ∧ p = ⟨k, 0⟩ₖ}
  have hext : ∀ t p, p ∈ ext t ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      (p ∈ t ∨ ∃ k, k ∉ domain t ∧ p = ⟨k, 0⟩ₖ) := fun t p => by simp only [ext, mem_sep_iff]
  have hextd : ℒₛₑₜ-function₁ ext := by
    have : ℒₛₑₜ-relation (fun y t : M => ∀ p, p ∈ y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
        (p ∈ t ∨ ∃ k, k ∉ domain t ∧ p = ⟨k, 0⟩ₖ)) := by clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hext]
    exact Iff.rfl
  have hextm : ∀ n ∈ (ω : M), ∀ t ∈ (ω : M) ^ n, ext t ∈ (ω : M) ^ (ω : M) ∧ (ext t) ↾ n = t := by
    intro n hn t ht
    obtain ⟨p, hp, hpt⟩ := exists_extension hn ht zero_mem_ω
    have hdom := domain_eq_of_mem_function ht
    have hnω := subset_omega_of_mem n hn
    have h₁ : ext t ∈ (ω : M) ^ (ω : M) := by
      refine mem_function.intro (fun q hq => ((hext t q).1 hq).1) fun k hk => ?_
      by_cases hkn : k ∈ n
      · have hkt := kpair_value_mem ht hkn
        refine ⟨t ‘ k, (hext t _).2 ⟨kpair_mem_iff.2 ⟨hk, value_mem ht hkn⟩, .inl hkt⟩,
          fun y hy => ?_⟩
        rcases ((hext t _).1 hy).2 with h | ⟨k', hk', h⟩
        · exact (value_eq ht h).symm
        · exact absurd ((kpair_iff.1 h).1 ▸ hdom ▸ hkn) hk'
      · refine ⟨0, (hext t _).2 ⟨by simp [hk], .inr ⟨k, hdom ▸ hkn, rfl⟩⟩, fun y hy => ?_⟩
        rcases ((hext t _).1 hy).2 with h | ⟨k', hk', h⟩
        · exact absurd (mem_of_mem_functions ht h).1 hkn
        · exact (kpair_iff.1 h).2
    refine ⟨h₁, function_ext (restrict_mem_function h₁ hn) ht fun k hk y _ hy => ?_⟩
    obtain ⟨hy, -⟩ := kpair_mem_restrict_iff.1 hy
    rw [← value_eq h₁ hy, value_eq h₁ ((hext t _).2 ⟨kpair_mem_iff.2 ⟨hnω k hk, value_mem ht hk⟩,
      .inl (kpair_value_mem ht hk)⟩)]
    exact kpair_value_mem ht hk
  have hfin : ∀ t ∈ finSeq (ω : M), domain t ∈ (ω : M) ∧ t ∈ (ω : M) ^ domain t := fun t ht => by
    obtain ⟨n, hn, htn⟩ := mem_finSeq_iff.1 ht
    rw [domain_eq_of_mem_function htn]; exact ⟨hn, htn⟩
  obtain ⟨G, hG, hGr⟩ := exists_graph (X := finSeq (ω : M)) (Y := (ω : M))
    (fun t => (H (ext t)) ‘ (domain t)) (by clear * - hH hextd; definability) fun t ht =>
      value_mem (hmem _ (hextm _ (hfin t ht).1 t (hfin t ht).2).1) (hfin t ht).1
  obtain ⟨p, hp, hpG⟩ := exists_play_following hG
  refine ⟨p, hp, play_ext (hmem p hp) hp fun k hk => ?_⟩
  obtain ⟨hfs, hval⟩ := hpG k hk
  have hdom := domain_restrict_of_play hp hk
  have he := hextm k hk _ (restrict_mem_function hp hk)
  rw [hval, value_eq hG ((hGr _ _).2 ⟨hfs, rfl⟩), hdom]
  exact hdep p hp _ he.1 k hk he.2.symm

/-- Prefixing a digit to a real. -/
lemma exists_cons {a x : M} (ha : a ∈ (ω : M)) (hx : x ∈ (ω : M) ^ (ω : M)) :
    ∃ y ∈ (ω : M) ^ (ω : M), y ‘ 0 = a ∧ ∀ k ∈ (ω : M), y ‘ (succ k) = x ‘ k := by
  obtain ⟨y, hy⟩ := separation_exists ((ω : M) ×ˢ (ω : M))
    (fun p => p = ⟨0, a⟩ₖ ∨ ∃ k, p = ⟨succ k, x ‘ k⟩ₖ) (by clear * -; definability)
  have hyf : y ∈ (ω : M) ^ (ω : M) := by
    refine mem_function.intro (fun p hp => ((hy p).1 hp).1) fun n hn => ?_
    rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
    · refine ⟨a, (hy _).2 ⟨by simp [ha], .inl rfl⟩, fun b hb => ?_⟩
      rcases ((hy _).1 hb).2 with h | ⟨k, h⟩
      · exact (kpair_iff.1 h).2
      · exact absurd (kpair_iff.1 h).1.symm (succ_ne_zero k)
    · refine ⟨x ‘ k, (hy _).2 ⟨kpair_mem_iff.2 ⟨hn, value_mem hx hk⟩, .inr ⟨k, rfl⟩⟩,
        fun b hb => ?_⟩
      rcases ((hy _).1 hb).2 with h | ⟨k', h⟩
      · exact absurd (kpair_iff.1 h).1 (succ_ne_zero k)
      · obtain ⟨h₁, h₂⟩ := kpair_iff.1 h
        rw [h₂, succ_inj.1 h₁]
  refine ⟨y, hyf, value_eq hyf ((hy _).2 ⟨by simp [ha], .inl rfl⟩), fun k hk => ?_⟩
  exact value_eq hyf ((hy _).2 ⟨kpair_mem_iff.2 ⟨ω_succ_closed hk, value_mem hx hk⟩, .inr ⟨k, rfl⟩⟩)

/-! ### Positions -/

/-- `q` is a position: a pair `⟨n, a⟩` with `n ∈ ω` and `a ⊆ n`. It stands for the statement that
the set under construction has the intersection `a` with `n`. -/
def IsPos (q : M) : Prop := ∃ n a, q = ⟨n, a⟩ₖ ∧ n ∈ (ω : M) ∧ a ⊆ n

instance IsPos.definable : ℒₛₑₜ-predicate[M] IsPos := by unfold IsPos; definability

/-- The position `q'` properly extends the position `q`. -/
def Ext (q q' : M) : Prop := IsPos q ∧ IsPos q' ∧ kpair.π₁ q ∈ kpair.π₁ q' ∧
  kpair.π₂ q' ∩ kpair.π₁ q = kpair.π₂ q

instance Ext.definable : ℒₛₑₜ-relation[M] Ext := by unfold Ext; definability

/-- The position `q` with the membership of `m` reversed. -/
noncomputable def flip (m q : M) : M :=
  ⟨kpair.π₁ q, (kpair.π₂ q \ {m}) ∪ ({m} \ kpair.π₂ q)⟩ₖ

instance flip_definable : ℒₛₑₜ-function₂[M] flip := by unfold flip; definability

lemma mem_flip {m q i : M} : i ∈ kpair.π₂ (flip m q) ↔
    (i ≠ m ∧ i ∈ kpair.π₂ q) ∨ (i = m ∧ m ∉ kpair.π₂ q) := by
  simp only [flip, kpair.π₂_kpair, mem_union_iff, mem_sdiff_iff, mem_singleton_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨rfl, h⟩); exacts [.inl ⟨h', h⟩, .inr ⟨rfl, h⟩]
  · rintro (⟨h, h'⟩ | ⟨rfl, h⟩); exacts [.inl ⟨h', h⟩, .inr ⟨rfl, h⟩]

@[simp] lemma flip_fst (m q : M) : kpair.π₁ (flip m q) = kpair.π₁ q := by simp [flip]

lemma IsPos.fst {q : M} (h : IsPos q) : kpair.π₁ q ∈ (ω : M) ∧ kpair.π₂ q ⊆ kpair.π₁ q := by
  obtain ⟨n, a, rfl, hn, ha⟩ := h; simpa using ⟨hn, ha⟩

lemma IsPos.eta {q : M} (h : IsPos q) : q = ⟨kpair.π₁ q, kpair.π₂ q⟩ₖ := by
  obtain ⟨n, a, rfl, hn, ha⟩ := h; simp

lemma IsPos.flip {m q : M} (h : IsPos q) (hm : m ∈ kpair.π₁ q) : IsPos (flip m q) := by
  refine ⟨kpair.π₁ q, _, rfl, h.fst.1, fun i hi => ?_⟩
  have : i ∈ kpair.π₂ (ADPlus.flip m q) := by simpa [ADPlus.flip] using hi
  rcases mem_flip.1 this with ⟨-, hi⟩ | ⟨rfl, -⟩
  · exact h.fst.2 i hi
  · exact hm

lemma flip_flip {m q : M} (h : IsPos q) : flip m (flip m q) = q := by
  rw [flip, h.eta, flip_fst]
  simp only [kpair.π₁_kpair, kpair_iff, true_and]
  ext i
  have h₁ := mem_flip (m := m) (q := q) (i := i)
  rw [← h.eta]
  simp only [mem_union_iff, mem_sdiff_iff, mem_singleton_iff, h₁]
  by_cases him : i = m
  · subst him; by_cases hiq : i ∈ kpair.π₂ q <;> simp [hiq]
  · simp [him]

lemma Ext.flip {m q q' : M} (h : Ext q q') (hm : m ∈ kpair.π₁ q) : Ext (flip m q) (flip m q') := by
  obtain ⟨hq, hq', hlt, hr⟩ := h
  have ho : IsOrdinal (kpair.π₁ q') := IsOrdinal.nat hq'.fst.1
  have hm' : m ∈ kpair.π₁ q' := ho.transitive _ hlt _ hm
  refine ⟨hq.flip hm, hq'.flip hm', by simpa using hlt, ?_⟩
  have key : ∀ i ∈ kpair.π₁ q, (i ∈ kpair.π₂ q' ↔ i ∈ kpair.π₂ q) := fun i hi => by
    rw [← hr, mem_inter_iff, and_iff_left hi]
  ext i
  rw [mem_inter_iff, flip_fst, mem_flip, mem_flip]
  constructor
  · rintro ⟨⟨hne, hi⟩ | ⟨rfl, hi⟩, hiq⟩
    · exact .inl ⟨hne, (key i hiq).1 hi⟩
    · exact .inr ⟨rfl, fun h => hi ((key i hiq).2 h)⟩
  · rintro (⟨hne, hi⟩ | ⟨rfl, hi⟩)
    · have hiq := hq.fst.2 i hi
      exact ⟨.inl ⟨hne, (key i hiq).2 hi⟩, hiq⟩
    · exact ⟨.inr ⟨rfl, fun h => hi ((key i hm).1 h)⟩, hm⟩

lemma Ext.subset {q q' : M} (h : Ext q q') : kpair.π₂ q ⊆ kpair.π₂ q' := fun i hi => by
  rw [← h.2.2.2] at hi; exact (mem_inter_iff.1 hi).1

lemma Ext.not_mem {q q' i : M} (h : Ext q q') (hi : i ∈ kpair.π₁ q) (hiq : i ∉ kpair.π₂ q) :
    i ∉ kpair.π₂ q' := fun h' => hiq (by rw [← h.2.2.2]; exact mem_inter_iff.2 ⟨h', hi⟩)

lemma Ext.fst_mem {q q' i : M} (h : Ext q q') (hi : i ∈ kpair.π₁ q) : i ∈ kpair.π₁ q' :=
  (IsOrdinal.nat h.2.1.fst.1).transitive _ h.2.2.1 _ hi

/-! ### Coding positions by natural numbers -/

/-- A countable set has an injection into `ω` that is inverse to the enumeration. -/
lemma exists_code_of_enum {e A : M} (he : IsEnum e A) :
    ∃ c ∈ (ω : M) ^ A, ∀ a ∈ A, e ‘ (c ‘ a) = a := by
  let Q : M → M → Prop := fun s u => u ∈ (ω : M) ∧ ⟨u, s⟩ₖ ∈ e ∧ ∀ v ∈ u, ⟨v, s⟩ₖ ∉ e
  have hQ : ℒₛₑₜ-relation Q := by unfold Q; clear * -; definability
  have hex : ∀ s ∈ A, ∃ u, Q s u := fun s hs => by
    obtain ⟨u, hu, hus⟩ := he.2 s hs
    obtain ⟨v, ⟨hv, hvs, hmin⟩, -⟩ := exists_least_ordinal (fun u => ⟨u, s⟩ₖ ∈ e)
      (by clear * -; definability) ⟨u, IsOrdinal.nat hu, hus⟩
    refine ⟨v, ?_, hvs, hmin⟩
    have := IsOrdinal.nat hu
    rcases IsOrdinal.mem_trichotomy (α := v) (β := u) with h | rfl | h
    · exact subset_omega_of_mem u hu v h
    · exact hu
    · exact absurd hus (hmin u h)
  have huniq : ∀ s u v, Q s u → Q s v → u = v := fun s u v hu hv => by
    have := IsOrdinal.nat hu.1; have := IsOrdinal.nat hv.1
    rcases IsOrdinal.mem_trichotomy (α := u) (β := v) with h | h | h
    · exact absurd hu.2.1 (hv.2.2 u h)
    · exact h
    · exact absurd hv.2.1 (hu.2.2 v h)
  obtain ⟨c, hc⟩ := separation_exists (A ×ˢ (ω : M)) (fun p => ∃ s u, p = ⟨s, u⟩ₖ ∧ Q s u)
    (by clear * - hQ; definability)
  have hc' : ∀ s u, ⟨s, u⟩ₖ ∈ c ↔ s ∈ A ∧ Q s u := fun s u => by
    rw [hc, kpair_mem_iff]
    constructor
    · rintro ⟨⟨hs, -⟩, s', u', h, h'⟩; obtain ⟨rfl, rfl⟩ := kpair_iff.1 h; exact ⟨hs, h'⟩
    · rintro ⟨hs, h⟩; exact ⟨⟨hs, h.1⟩, s, u, rfl, h⟩
  have hcf : c ∈ (ω : M) ^ A := mem_function.intro (fun p hp => ((hc p).1 hp).1) fun s hs => by
    obtain ⟨u, hu⟩ := hex s hs
    exact ⟨u, (hc' s u).2 ⟨hs, hu⟩, fun v hv => huniq s v u ((hc' s v).1 hv).2 hu⟩
  refine ⟨c, hcf, fun s hs => ?_⟩
  have h₁ := ((hc' _ _).1 (kpair_value_mem hcf hs)).2.2.1
  exact value_eq_of_unique h₁ fun y' hy' => he.1 _ _ _ hy' h₁

/-- There are `e` and `κ` with `κ(q) ∈ ω` for all `q` and `e(κ(q)) = q` for every position `q`. -/
lemma exists_pos_code : ∃ e κ : M, (∀ q, κ ‘ q ∈ (ω : M)) ∧ ∀ q, IsPos q → e ‘ (κ ‘ q) = q := by
  classical
  obtain ⟨A, hA⟩ := separation_exists ((ω : M) ×ˢ ℘ (ω : M)) IsPos (by definability)
  have hA' : ∀ q, q ∈ A ↔ IsPos q := fun q => by
    rw [hA, and_iff_right_iff_imp]
    rintro ⟨n, a, rfl, hn, ha⟩
    exact kpair_mem_iff.2 ⟨hn, mem_power_iff.2 (subset_trans ha (subset_omega_of_mem n hn))⟩
  obtain ⟨e₀, he₀, hes₀⟩ := exists_enumeration (M := M)
  -- the finite sequence `s` codes the position `⟨dom s, {i : s(i) = 1}⟩`
  obtain ⟨e, he⟩ := separation_exists ((ω : M) ×ˢ A) (fun p => ∃ u s q, p = ⟨u, q⟩ₖ ∧ ⟨u, s⟩ₖ ∈ e₀ ∧
    kpair.π₁ q = domain s ∧ ∀ i ∈ kpair.π₁ q, i ∈ kpair.π₂ q ↔ s ‘ i = 1)
    (by clear * -; definability)
  have henum : IsEnum e A := by
    refine ⟨fun u q q' hq hq' => ?_, fun q hq => ?_⟩
    · obtain ⟨hqA, u₁, s, q₁, h, hus, hd, hs⟩ := (he _).1 hq
      obtain ⟨hqA', u₂, s', q₂, h', hus', hd', hs'⟩ := (he _).1 hq'
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h'
      obtain rfl := he₀ _ _ _ hus hus'
      have hp := (hA' _).1 (kpair_mem_iff.1 hqA).2
      have hp' := (hA' _).1 (kpair_mem_iff.1 hqA').2
      rw [hp.eta, hp'.eta, kpair_iff]
      refine ⟨hd.trans hd'.symm, ?_⟩
      ext i
      constructor
      · intro hi
        have hi₁ := hp.fst.2 i hi
        exact (hs' i (hd' ▸ hd ▸ hi₁)).2 ((hs i hi₁).1 hi)
      · intro hi
        have hi₁ := hp'.fst.2 i hi
        exact (hs i (hd ▸ hd' ▸ hi₁)).2 ((hs' i hi₁).1 hi)
    · have hp := (hA' _).1 hq
      obtain ⟨s, hs, hsr⟩ := exists_graph (X := kpair.π₁ q) (Y := (ω : M))
        (fun i => if i ∈ kpair.π₂ q then 1 else 0)
        (by
          change ℒₛₑₜ-relation (fun y i : M => y = if i ∈ kpair.π₂ q then 1 else 0)
          simp only [eq_ite_iff]
          clear * -; definability)
        fun i _ => by split_ifs <;> simp
      obtain ⟨u, hu, hus⟩ := hes₀ s (mem_finSeq_iff.2 ⟨_, hp.fst.1, hs⟩)
      refine ⟨u, hu, (he _).2 ⟨kpair_mem_iff.2 ⟨hu, hq⟩, u, s, q, rfl, hus,
        (domain_eq_of_mem_function hs).symm, fun i hi => ?_⟩⟩
      rw [value_eq hs ((hsr _ _).2 ⟨hi, rfl⟩)]
      split_ifs with h <;> simp [h]
  obtain ⟨κ, hκ, hκe⟩ := exists_code_of_enum henum
  refine ⟨e, κ, fun q => ?_, fun q hq => hκe q ((hA' q).2 hq)⟩
  by_cases hq : q ∈ A
  · exact value_mem hκ hq
  · have : κ ‘ q = 0 := by
      rw [zero_def]
      ext z
      simp only [value, mem_sep_iff, not_mem_empty, iff_false]
      rintro ⟨-, y, -, hy⟩
      exact hq (mem_of_mem_functions hκ hy).1
    rw [this]; exact zero_mem_ω

/-! ### The game -/

/-- The `n`th position in the sequence coded by the real `x`. -/
noncomputable def posAt (e x n : M) : M := e ‘ (x ‘ n)

instance posAt_definable : ℒₛₑₜ-function₃[M] posAt := by unfold posAt; definability

/-- Up to round `n` all moves are legal: `x` gives the positions of player I and `y` those of player
II, and each position properly extends the previous one. -/
def LegalBelow (e x y n : M) : Prop :=
  ∀ k ∈ n, Ext (posAt e x k) (posAt e y k) ∧ Ext (posAt e y k) (posAt e x (succ k))

instance LegalBelow.definable : ℒₛₑₜ-relation₄[M] LegalBelow := by unfold LegalBelow; definability

/-- The set of natural numbers constructed in the run. -/
noncomputable def resultOf (e x : M) : M :=
  {i ∈ (ω : M) ; ∃ n ∈ (ω : M), i ∈ kpair.π₂ (posAt e x n)}

lemma mem_resultOf_iff {e x i : M} :
    i ∈ resultOf e x ↔ i ∈ (ω : M) ∧ ∃ n ∈ (ω : M), i ∈ kpair.π₂ (posAt e x n) := by
  simp only [resultOf, mem_sep_iff]

instance resultOf_definable : ℒₛₑₜ-function₂[M] resultOf := by
  have : ℒₛₑₜ-relation₃[M] (fun a e x => ∀ i, i ∈ a ↔ i ∈ (ω : M) ∧ ∃ n ∈ (ω : M),
    i ∈ kpair.π₂ (posAt e x n)) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_resultOf_iff]
  exact Iff.rfl

/-- Player I wins: the first position is legal, and either player II is the first to break the rule,
or nobody does and the resulting set is in `F`. -/
def FlipWin (e F x y : M) : Prop := IsPos (posAt e x 0) ∧
  ((∃ n ∈ (ω : M), ¬ Ext (posAt e x n) (posAt e y n) ∧ LegalBelow e x y n) ∨
    (LegalBelow e x y ω ∧ resultOf e x ∈ F))

instance FlipWin.definable : ℒₛₑₜ-relation₄[M] FlipWin := by unfold FlipWin; definability

/-! ### Comparing two runs -/

section boards

variable {e m x y x' y' : M}

/-- In a legal run the second coordinates of the positions increase. -/
lemma mem_resultOf_iff' (h : LegalBelow e x y ω) {i : M} (hi : i ∈ (ω : M)) :
    i ∈ resultOf e x ↔ ∃ n ∈ (ω : M), i ∈ kpair.π₂ (posAt e y n) := by
  rw [mem_resultOf_iff]
  constructor
  · rintro ⟨-, n, hn, hin⟩; exact ⟨n, hn, (h n hn).1.subset i hin⟩
  · rintro ⟨n, hn, hin⟩; exact ⟨hi, succ n, ω_succ_closed hn, (h n hn).2.subset i hin⟩

/-- A number decided negatively in the first position never enters. -/
lemma not_mem_of_legal (h : LegalBelow e x y ω) {i : M} (hi : i ∈ kpair.π₁ (posAt e x 0))
    (hi' : i ∉ kpair.π₂ (posAt e x 0)) : ∀ n ∈ (ω : M), i ∈ kpair.π₁ (posAt e x n) ∧
      i ∉ kpair.π₂ (posAt e x n) := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact ⟨hi, hi'⟩
  · intro n hn ih
    have h₁ := (h n hn).1
    have h₂ := (h n hn).2
    exact ⟨h₂.fst_mem (h₁.fst_mem ih.1), h₂.not_mem (h₁.fst_mem ih.1) (h₁.not_mem ih.1 ih.2)⟩

lemma not_mem_of_legal' (h : LegalBelow e x y ω) {i : M} (hi : i ∈ kpair.π₁ (posAt e y 0))
    (hi' : i ∉ kpair.π₂ (posAt e y 0)) : ∀ n ∈ (ω : M), i ∈ kpair.π₁ (posAt e y n) ∧
      i ∉ kpair.π₂ (posAt e y n) := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact ⟨hi, hi'⟩
  · intro n hn ih
    have h₂ := (h n hn).2
    have h₁ := (h _ (ω_succ_closed hn)).1
    exact ⟨h₁.fst_mem (h₂.fst_mem ih.1), h₁.not_mem (h₂.fst_mem ih.1) (h₂.not_mem ih.1 ih.2)⟩

end boards

/-- `F` is a flip family: changing the membership of one number in a set of natural numbers always
changes its membership in `F`. -/
def IsFlipFamily (F : M) : Prop :=
  ∀ a ⊆ (ω : M), ∀ i ∈ (ω : M), i ∉ a → (a ∈ F ↔ insert i a ∉ F)

/-- Player II has no winning strategy in the game for a flip family. -/
lemma flip_no_II {e F : M} (hF : IsFlipFamily F) {x y x' y' : M}
    (h₀ : posAt e x 0 = ⟨1, ∅⟩ₖ)
    (hx' : ∀ n ∈ (ω : M), IsPos (posAt e y n) → 0 ∈ kpair.π₁ (posAt e y n) →
      posAt e x' n = flip 0 (posAt e y n))
    (hx : ∀ n ∈ (ω : M), IsPos (posAt e y' n) → 0 ∈ kpair.π₁ (posAt e y' n) →
      posAt e x (succ n) = flip 0 (posAt e y' n))
    (hw : ¬ FlipWin e F x y) (hw' : ¬ FlipWin e F x' y') : False := by
  have hp₀ : IsPos (posAt e x 0) := h₀ ▸ ⟨1, ∅, rfl, one_mem_ω, by simp⟩
  have hfl : ∀ q : M, IsPos q → flip 0 (flip 0 q) = q := fun q hq => flip_flip hq
  -- all moves are legal on both boards
  have key : ∀ n ∈ (ω : M), ∀ k ∈ n, Ext (posAt e x k) (posAt e y k) ∧
      Ext (posAt e x' k) (posAt e y' k) ∧ (0 : M) ∈ kpair.π₁ (posAt e x k) := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro k hk; simp [zero_def] at hk
    · intro n hn ih
      -- the moves of player I before round `n` are legal
      have hI : ∀ k ∈ n, Ext (posAt e y k) (posAt e x (succ k)) := fun k hk => by
        have hkω := subset_omega_of_mem n hn k hk
        obtain ⟨h₁, h₂, h0⟩ := ih k hk
        have h0' : (0 : M) ∈ kpair.π₁ (posAt e x' k) := by
          rw [hx' k hkω h₁.2.1 (h₁.fst_mem h0), flip_fst]; exact h₁.fst_mem h0
        have := h₂.flip h0'
        rwa [hx' k hkω h₁.2.1 (h₁.fst_mem h0), hfl _ h₁.2.1,
          ← hx k hkω h₂.2.1 (h₂.fst_mem h0')] at this
      have hL : LegalBelow e x y n := fun k hk => ⟨(ih k hk).1, hI k hk⟩
      have h0n : (0 : M) ∈ kpair.π₁ (posAt e x n) := by
        rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
        · rw [h₀]; simp
        · obtain ⟨h₁, -, h0⟩ := ih k (mem_succ_self k)
          exact (hI k (mem_succ_self k)).fst_mem (h₁.fst_mem h0)
      have h₁ : Ext (posAt e x n) (posAt e y n) := by
        by_contra hcon
        exact hw ⟨hp₀, .inl ⟨n, hn, hcon, hL⟩⟩
      have hexy : ∀ k ∈ succ n, Ext (posAt e x k) (posAt e y k) := fun k hk => by
        rcases mem_succ_iff.1 hk with rfl | hk
        exacts [h₁, (ih k hk).1]
      have h0y : ∀ k ∈ succ n, (0 : M) ∈ kpair.π₁ (posAt e x k) := fun k hk => by
        rcases mem_succ_iff.1 hk with rfl | hk
        exacts [h0n, (ih k hk).2.2]
      have hsub : succ n ⊆ (ω : M) := subset_omega_of_mem _ (ω_succ_closed hn)
      have hxp : ∀ k ∈ succ n, posAt e x' k = flip 0 (posAt e y k) := fun k hk =>
        hx' k (hsub k hk) (hexy k hk).2.1 ((hexy k hk).fst_mem (h0y k hk))
      have hL' : LegalBelow e x' y' n := fun k hk => by
        have hkω := subset_omega_of_mem n hn k hk
        have hsk : succ k ∈ succ n := by
          have hno : IsOrdinal n := IsOrdinal.nat hn
          have hko : IsOrdinal k := IsOrdinal.nat hkω
          rcases IsOrdinal.mem_trichotomy (α := succ k) (β := succ n) with h | h | h
          · exact h
          · exact absurd (succ_inj.1 h ▸ hk) (mem_irrefl _)
          · rcases mem_succ_iff.1 h with h | h
            · exact absurd (h ▸ mem_succ_iff.2 (.inr hk)) (mem_irrefl _)
            · exact absurd h (mem_asymm (mem_succ_iff.2 (.inr hk)))
        refine ⟨(ih k hk).2.1, ?_⟩
        have h₂ := hexy (succ k) hsk
        have h₃ := h₂.flip (h0y (succ k) hsk)
        have hy'p := (ih k hk).2.1.2.1
        have hks : k ∈ succ n := mem_succ_iff.2 (.inr hk)
        have h0' : (0 : M) ∈ kpair.π₁ (posAt e y' k) := (ih k hk).2.1.fst_mem (by
          rw [hxp k hks, flip_fst]; exact (hexy k hks).fst_mem (h0y k hks))
        rwa [hx k hkω hy'p h0', hfl _ hy'p, ← hxp (succ k) hsk] at h₃
      have hp₀' : IsPos (posAt e x' 0) := by
        have h0s : (0 : M) ∈ succ n := by
          rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
          · exact mem_succ_self _
          · have : IsOrdinal (succ (succ k)) := IsOrdinal.nat (ω_succ_closed (ω_succ_closed hk))
            exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨_, mem_succ_self _⟩
        rw [hxp 0 h0s]
        exact (hexy 0 h0s).2.1.flip ((hexy 0 h0s).fst_mem (h0y 0 h0s))
      have h₂ : Ext (posAt e x' n) (posAt e y' n) := by
        by_contra hcon
        exact hw' ⟨hp₀', .inl ⟨n, hn, hcon, hL'⟩⟩
      intro k hk
      rcases mem_succ_iff.1 hk with rfl | hk
      · exact ⟨h₁, h₂, h0n⟩
      · exact ih k hk
  have hall : ∀ k ∈ (ω : M), Ext (posAt e x k) (posAt e y k) ∧
      Ext (posAt e x' k) (posAt e y' k) ∧ (0 : M) ∈ kpair.π₁ (posAt e x k) := fun k hk =>
    key (succ k) (ω_succ_closed hk) k (mem_succ_self k)
  have hxp : ∀ k ∈ (ω : M), posAt e x' k = flip 0 (posAt e y k) := fun k hk =>
    hx' k hk (hall k hk).1.2.1 ((hall k hk).1.fst_mem (hall k hk).2.2)
  have hy0 : ∀ k ∈ (ω : M), (0 : M) ∈ kpair.π₁ (posAt e y' k) := fun k hk =>
    (hall k hk).2.1.fst_mem (by
      rw [hxp k hk, flip_fst]; exact (hall k hk).1.fst_mem (hall k hk).2.2)
  have hL : LegalBelow e x y ω := fun k hk => by
    obtain ⟨h₁, h₂, h0⟩ := hall k hk
    refine ⟨h₁, ?_⟩
    have h0' : (0 : M) ∈ kpair.π₁ (posAt e x' k) := by
      rw [hxp k hk, flip_fst]; exact h₁.fst_mem h0
    have := h₂.flip h0'
    rwa [hxp k hk, hfl _ h₁.2.1, ← hx k hk h₂.2.1 (hy0 k hk)] at this
  have hL' : LegalBelow e x' y' ω := fun k hk => by
    refine ⟨(hall k hk).2.1, ?_⟩
    have hsk := ω_succ_closed hk
    have h₃ := (hall _ hsk).1.flip (hall _ hsk).2.2
    have hy'p := (hall k hk).2.1.2.1
    rwa [hx k hk hy'p (hy0 k hk), hfl _ hy'p, ← hxp _ hsk] at h₃
  -- the two results differ exactly in the number `0`
  have hr : resultOf e x ∉ F := fun h => hw ⟨hp₀, .inr ⟨hL, h⟩⟩
  have hr' : resultOf e x' ∉ F := fun h => hw' ⟨(hall 0 zero_mem_ω).2.1.1, .inr ⟨hL', h⟩⟩
  have h0 : (0 : M) ∉ resultOf e x := fun h => by
    obtain ⟨-, n, hn, h⟩ := mem_resultOf_iff.1 h
    exact (not_mem_of_legal hL (by rw [h₀]; simp) (by rw [h₀]; simp) n hn).2 h
  have hres : resultOf e x' = insert 0 (resultOf e x) := by
    ext i
    rw [mem_insert, mem_resultOf_iff]
    constructor
    · rintro ⟨hi, n, hn, h⟩
      rw [hxp n hn] at h
      rcases mem_flip.1 h with ⟨-, h⟩ | ⟨h, -⟩
      · exact .inr ((mem_resultOf_iff' hL hi).2 ⟨n, hn, h⟩)
      · exact .inl h
    · rintro (rfl | h)
      · refine ⟨zero_mem_ω, 0, zero_mem_ω, ?_⟩
        rw [hxp 0 zero_mem_ω]
        refine mem_flip.2 (.inr ⟨rfl, ?_⟩)
        exact (hall 0 zero_mem_ω).1.not_mem (by rw [h₀]; simp) (by rw [h₀]; simp)
      · have hi := (mem_resultOf_iff.1 h).1
        obtain ⟨n, hn, h'⟩ := (mem_resultOf_iff' hL hi).1 h
        refine ⟨hi, n, hn, ?_⟩
        rw [hxp n hn]
        exact mem_flip.2 (.inl ⟨fun h₁ => h0 (h₁ ▸ h), h'⟩)
  have hsub : resultOf e x ⊆ (ω : M) := fun i hi => (mem_resultOf_iff.1 hi).1
  exact hr ((hF _ hsub 0 zero_mem_ω h0).2 (hres ▸ hr'))

/-- If player I wins and the first `n + 1` moves of player II are legal, so is the next move of I.
-/
lemma FlipWin.next {e F x y n : M} (h : FlipWin e F x y) (hn : n ∈ (ω : M))
    (hl : ∀ k ∈ succ n, Ext (posAt e x k) (posAt e y k)) :
    Ext (posAt e y n) (posAt e x (succ n)) := by
  rcases h.2 with ⟨N, hN, hNx, hL⟩ | ⟨hL, -⟩
  · have hNo : IsOrdinal N := IsOrdinal.nat hN
    have hno : IsOrdinal n := IsOrdinal.nat hn
    rcases IsOrdinal.mem_trichotomy (α := N) (β := n) with h | h | h
    · exact absurd (hl N (mem_succ_iff.2 (.inr h))) hNx
    · exact absurd (hl N (mem_succ_iff.2 (.inl h))) hNx
    · exact (hL n h).2
  · exact (hL n hn).2

/-- Player I has no winning strategy in the game for a flip family. -/
lemma flip_no_I {e F : M} (hF : IsFlipFamily F) {x y x' y' m a : M} (hm : m ∈ (ω : M)) (ha : a ⊆ m)
    (h₀ : posAt e x 0 = ⟨m, a⟩ₖ) (h₀' : posAt e x' 0 = ⟨m, a⟩ₖ) (hy₀ : posAt e y 0 = ⟨succ m, a⟩ₖ)
    (hy' : ∀ n ∈ (ω : M), IsPos (posAt e x (succ n)) → m ∈ kpair.π₁ (posAt e x (succ n)) →
      posAt e y' n = flip m (posAt e x (succ n)))
    (hy : ∀ n ∈ (ω : M), IsPos (posAt e x' (succ n)) → m ∈ kpair.π₁ (posAt e x' (succ n)) →
      posAt e y (succ n) = flip m (posAt e x' (succ n)))
    (hw : FlipWin e F x y) (hw' : FlipWin e F x' y') : False := by
  have hfl : ∀ q : M, IsPos q → flip m (flip m q) = q := fun q hq => flip_flip hq
  have hpm : IsPos (⟨m, a⟩ₖ : M) := ⟨m, a, rfl, hm, ha⟩
  have hsm := ω_succ_closed hm
  have hma : m ∉ a := fun h => mem_irrefl m (ha m h)
  have key : ∀ n ∈ (ω : M), ∀ k ∈ n, Ext (posAt e x k) (posAt e y k) ∧
      Ext (posAt e y k) (posAt e x (succ k)) ∧ Ext (posAt e x' k) (posAt e y' k) ∧
      Ext (posAt e y' k) (posAt e x' (succ k)) ∧ m ∈ kpair.π₁ (posAt e y k) ∧
      m ∈ kpair.π₁ (posAt e y' k) := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro k hk; simp [zero_def] at hk
    · intro n hn ih
      have h₁ : Ext (posAt e x n) (posAt e y n) ∧ m ∈ kpair.π₁ (posAt e y n) := by
        rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
        · rw [h₀, hy₀]
          refine ⟨⟨hpm, ⟨succ m, a, rfl, hsm, subset_trans ha (by simp)⟩, by simp, ?_⟩, by simp⟩
          simp only [kpair.π₁_kpair, kpair.π₂_kpair]
          exact inter_eq_left_of_subset ha
        · obtain ⟨-, i₂, -, i₄, i₅, i₆⟩ := ih k (mem_succ_self k)
          have := i₄.flip i₆
          rw [hy' k hk i₂.2.1 (i₂.fst_mem i₅), hfl _ i₂.2.1,
            ← hy k hk i₄.2.1 (i₄.fst_mem i₆)] at this
          exact ⟨this, this.fst_mem (i₂.fst_mem i₅)⟩
      have h₂ : Ext (posAt e y n) (posAt e x (succ n)) := hw.next hn fun k hk => by
        rcases mem_succ_iff.1 hk with rfl | hk
        exacts [h₁.1, (ih k hk).1]
      have h₃ : Ext (posAt e x' n) (posAt e y' n) := by
        rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
        · have hx1 := h₂.2.1
          have hmx : m ∈ kpair.π₁ (posAt e x (succ 0)) := h₂.fst_mem h₁.2
          rw [h₀', hy' 0 zero_mem_ω hx1 hmx]
          refine ⟨hpm, hx1.flip hmx, by simpa using hmx, ?_⟩
          have hr := h₂.2.2.2
          rw [hy₀] at hr
          simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hr ⊢
          ext i
          rw [mem_inter_iff, mem_flip]
          constructor
          · rintro ⟨⟨-, hi⟩ | ⟨rfl, -⟩, him⟩
            · rw [← hr]; exact mem_inter_iff.2 ⟨hi, mem_succ_iff.2 (.inr him)⟩
            · exact absurd him (mem_irrefl _)
          · intro hi
            have him := ha i hi
            rw [← hr] at hi
            exact ⟨.inl ⟨ne_of_mem him, (mem_inter_iff.1 hi).1⟩, him⟩
        · obtain ⟨-, -, -, i₄, -, i₆⟩ := ih k (mem_succ_self k)
          have := h₂.flip h₁.2
          rwa [hy k hk i₄.2.1 (i₄.fst_mem i₆), hfl _ i₄.2.1,
            ← hy' _ hn h₂.2.1 (h₂.fst_mem h₁.2)] at this
      have h₆ : m ∈ kpair.π₁ (posAt e y' n) := by
        rw [hy' n hn h₂.2.1 (h₂.fst_mem h₁.2), flip_fst]; exact h₂.fst_mem h₁.2
      have h₄ : Ext (posAt e y' n) (posAt e x' (succ n)) := hw'.next hn fun k hk => by
        rcases mem_succ_iff.1 hk with rfl | hk
        exacts [h₃, (ih k hk).2.2.1]
      intro k hk
      rcases mem_succ_iff.1 hk with rfl | hk
      · exact ⟨h₁.1, h₂, h₃, h₄, h₁.2, h₆⟩
      · exact ih k hk
  have hall := fun k (hk : k ∈ (ω : M)) => key (succ k) (ω_succ_closed hk) k (mem_succ_self k)
  have hL : LegalBelow e x y ω := fun k hk => ⟨(hall k hk).1, (hall k hk).2.1⟩
  have hL' : LegalBelow e x' y' ω := fun k hk => ⟨(hall k hk).2.2.1, (hall k hk).2.2.2.1⟩
  have hr : resultOf e x ∈ F := by
    rcases hw.2 with ⟨N, hN, hNx, -⟩ | ⟨-, h⟩
    · exact absurd (hL N hN).1 hNx
    · exact h
  have hr' : resultOf e x' ∈ F := by
    rcases hw'.2 with ⟨N, hN, hNx, -⟩ | ⟨-, h⟩
    · exact absurd (hL' N hN).1 hNx
    · exact h
  -- the number `m` never enters on the first board
  have hmy : ∀ n ∈ (ω : M), m ∉ kpair.π₂ (posAt e y n) := fun n hn =>
    (not_mem_of_legal' hL (by rw [hy₀]; simp) (by rw [hy₀]; simpa using hma) n hn).2
  have hym : ∀ n ∈ (ω : M), posAt e y' n = flip m (posAt e x (succ n)) := fun n hn =>
    hy' n hn (hall n hn).2.1.2.1 ((hall n hn).2.1.fst_mem (hall n hn).2.2.2.2.1)
  have hmr : m ∉ resultOf e x := fun h => by
    obtain ⟨n, hn, h⟩ := (mem_resultOf_iff' hL hm).1 h
    exact hmy n hn h
  have hres : resultOf e x' = insert m (resultOf e x) := by
    ext i
    rw [mem_insert]
    constructor
    · intro h
      have hi := (mem_resultOf_iff.1 h).1
      obtain ⟨n, hn, h⟩ := (mem_resultOf_iff' hL' hi).1 h
      rw [hym n hn] at h
      rcases mem_flip.1 h with ⟨-, h⟩ | ⟨h, -⟩
      · exact .inr (mem_resultOf_iff.2 ⟨hi, _, ω_succ_closed hn, h⟩)
      · exact .inl h
    · rintro (rfl | h)
      · refine (mem_resultOf_iff' hL' hm).2 ⟨0, zero_mem_ω, ?_⟩
        rw [hym 0 zero_mem_ω]
        exact mem_flip.2 (.inr ⟨rfl, (hall 0 zero_mem_ω).2.1.not_mem (hall 0 zero_mem_ω).2.2.2.2.1
          (hmy 0 zero_mem_ω)⟩)
      · have hi := (mem_resultOf_iff.1 h).1
        obtain ⟨n, hn, h'⟩ := (mem_resultOf_iff' hL hi).1 h
        refine (mem_resultOf_iff' hL' hi).2 ⟨n, hn, ?_⟩
        rw [hym n hn]
        exact mem_flip.2 (.inl ⟨fun h₁ => hmr (h₁ ▸ h), (hall n hn).2.1.subset i h'⟩)
  have hsub : resultOf e x ⊆ (ω : M) := fun i hi => (mem_resultOf_iff.1 hi).1
  exact (hF _ hsub m hm hmr).1 hr (hres ▸ hr')

/-! ### The two boards from one strategy -/

lemma succ_mem_succ {i k : M} (hk : IsOrdinal k) (hi : i ∈ k) : succ i ∈ succ k := by
  have hio : IsOrdinal i := IsOrdinal.of_mem hi
  rcases IsOrdinal.mem_trichotomy (α := succ i) (β := succ k) with h | h | h
  · exact h
  · exact absurd (succ_inj.1 h ▸ hi) (mem_irrefl _)
  · rcases mem_succ_iff.1 h with h | h
    · exact absurd (h ▸ mem_succ_iff.2 (.inr hi)) (mem_irrefl _)
    · exact absurd h (mem_asymm (mem_succ_iff.2 (.inr hi)))

/-- `x` and `y` have the same digits below `k`. -/
def Agree (x y k : M) : Prop := ∀ i ∈ k, x ‘ i = y ‘ i

lemma LII_agree {c t x y k : M} (hx : x ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M))
    (hLx : LII c t x ∈ (ω : M) ^ (ω : M)) (hLy : LII c t y ∈ (ω : M) ^ (ω : M)) (hk : k ∈ (ω : M))
    (h : Agree x y k) : Agree (LII c t x) (LII c t y) k := fun i hi => by
  have hiω := subset_omega_of_mem k hk i hi
  have hko : IsOrdinal k := IsOrdinal.nat hk
  rw [LII_digit hLx hiω, LII_digit hLy hiω,
    (restrict_eq_iff hy hx (ω_succ_closed hiω)).2 fun l hl => ?_]
  rcases mem_succ_iff.1 hl with rfl | hl
  · exact h l hi
  · exact h l (hko.transitive _ hi _ hl)

lemma LI_agree {c t x y k : M} (hx : x ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M))
    (hLx : LI c t x ∈ (ω : M) ^ (ω : M)) (hLy : LI c t y ∈ (ω : M) ^ (ω : M)) (hk : k ∈ (ω : M))
    (h : Agree x y k) : Agree (LI c t x) (LI c t y) (succ k) := fun i hi => by
  have hiω := subset_omega_of_mem _ (ω_succ_closed hk) i hi
  have hko : IsOrdinal k := IsOrdinal.nat hk
  rw [LI_digit hLx hiω, LI_digit hLy hiω, (restrict_eq_iff hy hx hiω).2 fun l hl => ?_]
  rcases mem_succ_iff.1 hi with rfl | hi
  · exact h l hl
  · exact h l (hko.transitive _ hi _ hl)

/-- The real with first digit `a` and further digits those of `x`; here `P = {⟨k + 1, k⟩ : k ∈ ω}`.
-/
noncomputable def consR (P a x : M) : M := insert ⟨0, a⟩ₖ (compose P x)

instance consR_definable : ℒₛₑₜ-function₃[M] consR := by unfold consR; definability

lemma consR_spec {P a x : M} (hP : ∀ p, p ∈ P ↔ ∃ k ∈ (ω : M), p = ⟨succ k, k⟩ₖ) (ha : a ∈ (ω : M))
    (hx : x ∈ (ω : M) ^ (ω : M)) : consR P a x ∈ (ω : M) ^ (ω : M) ∧ (consR P a x) ‘ 0 = a ∧
      ∀ k ∈ (ω : M), (consR P a x) ‘ (succ k) = x ‘ k := by
  obtain ⟨y, hy, hy0, hys⟩ := exists_cons ha hx
  have : consR P a x = y := by
    ext p
    simp only [consR, mem_insert, mem_compose_iff]
    constructor
    · rintro (rfl | ⟨n, k, m, hn, hk, rfl⟩)
      · rw [← hy0]; exact kpair_value_mem hy zero_mem_ω
      · obtain ⟨k', hk', h⟩ := (hP _).1 hn
        obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
        rw [← value_eq hx hk, ← hys _ hk']
        exact kpair_value_mem hy (ω_succ_closed hk')
    · intro hp
      obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hy p hp)
      rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
      · left; rw [← value_eq hy hp, hy0]
      · refine .inr ⟨succ k, k, m, (hP _).2 ⟨k, hk, rfl⟩, ?_, rfl⟩
        rw [← value_eq hy hp, hys k hk]
        exact kpair_value_mem hx hk
  exact this ▸ ⟨hy, hy0, hys⟩

/-- The operation `flip m` on codes of positions. -/
lemma exists_flip_code {e κ : M} (hκ : ∀ q, κ ‘ q ∈ (ω : M))
    (heκ : ∀ q, IsPos q → e ‘ (κ ‘ q) = q) (m : M) : ∃ δ ∈ (ω : M) ^ (ω : M), ∀ u ∈ (ω : M),
      IsPos (e ‘ u) → m ∈ kpair.π₁ (e ‘ u) → e ‘ (δ ‘ u) = flip m (e ‘ u) := by
  obtain ⟨δ, hδ, hδr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
    (fun u => κ ‘ (flip m (e ‘ u))) (by clear * -; definability) fun _ _ => hκ _
  exact ⟨δ, hδ, fun u hu hp hm => by
    rw [value_eq hδ ((hδr _ _).2 ⟨hu, rfl⟩)]; exact heκ _ (hp.flip hm)⟩

/-- Two boards against a strategy of player I. -/
lemma flip_boards_I {F c s : M} (hF : IsFlipFamily F) {e κ P : M}
    (hκ : ∀ q, κ ‘ q ∈ (ω : M)) (heκ : ∀ q, IsPos q → e ‘ (κ ‘ q) = q)
    (hP' : ∀ p, p ∈ P ↔ ∃ k ∈ (ω : M), p = ⟨succ k, k⟩ₖ)
    (hwin : ∀ w ∈ (ω : M) ^ (ω : M), LI c s w ∈ (ω : M) ^ (ω : M) ∧ FlipWin e F (LI c s w) w) :
    False := by
  obtain ⟨σ, hσ, hσr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) succ (by definability)
    fun k hk => ω_succ_closed hk
  have hσv : ∀ k ∈ (ω : M), σ ‘ k = succ k := fun k hk => value_eq hσ ((hσr _ _).2 ⟨hk, rfl⟩)
  have hL : ∀ x ∈ (ω : M) ^ (ω : M), LI c s x ∈ (ω : M) ^ (ω : M) := fun x hx => (hwin x hx).1
  -- the first move `⟨m, a⟩` of player I
  have hid := identity_mem_function (ω : M)
  have hfirst : ∀ x ∈ (ω : M) ^ (ω : M), (LI c s x) ‘ 0 = s ‘ (c ‘ ∅) := fun x hx => by
    rw [LI_digit (hL x hx) zero_mem_ω, zero_def, restrict_empty_eq]
  obtain ⟨m, a, hma, hm, ha⟩ := (hwin _ hid).2.1
  have hpos0 : ∀ x ∈ (ω : M) ^ (ω : M), posAt e (LI c s x) 0 = ⟨m, a⟩ₖ := fun x hx => by
    rw [← hma, posAt, posAt, hfirst x hx, hfirst _ hid]
  obtain ⟨δ, hδ, hflip⟩ := exists_flip_code hκ heκ m
  have hq : IsPos (⟨succ m, a⟩ₖ : M) :=
    ⟨succ m, a, rfl, ω_succ_closed hm, subset_trans ha (by simp)⟩
  have hσL : ∀ x ∈ (ω : M) ^ (ω : M), compose σ (LI c s x) ∈ (ω : M) ^ (ω : M) := fun x hx =>
    compose_function hσ (hL x hx)
  -- `G(w)` is the sequence of moves of player II on the other board
  let G : M → M := fun x => compose (compose σ (LI c s x)) δ
  have hGR : ∀ x ∈ (ω : M) ^ (ω : M), G x ∈ (ω : M) ^ (ω : M) := fun x hx =>
    compose_function (hσL x hx) hδ
  have hGv : ∀ x ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M),
      (G x) ‘ n = δ ‘ ((LI c s x) ‘ (succ n)) := fun x hx n hn => by
    rw [value_compose (hσL x hx) hδ hn, value_compose hσ (hL x hx) hn, hσv n hn]
  have hGa : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ∀ k ∈ (ω : M), Agree x y k →
      Agree (G x) (G y) k := fun x hx y hy k hk h i hi => by
    have hiω := subset_omega_of_mem k hk i hi
    rw [hGv x hx i hiω, hGv y hy i hiω, LI_agree hx hy (hL x hx) (hL y hy) hk h (succ i)
      (succ_mem_succ (IsOrdinal.nat hk) hi)]
  let H : M → M := fun x => consR P (κ ‘ ⟨succ m, a⟩ₖ) (G (G x))
  have hH : ∀ x ∈ (ω : M) ^ (ω : M), H x ∈ (ω : M) ^ (ω : M) ∧ (H x) ‘ 0 = κ ‘ ⟨succ m, a⟩ₖ ∧
      ∀ k ∈ (ω : M), (H x) ‘ (succ k) = (G (G x)) ‘ k := fun x hx =>
    consR_spec hP' (hκ _) (hGR _ (hGR x hx))
  obtain ⟨w, hw, hHw⟩ := exists_fixed_real H (by unfold H G; clear * -; definability)
    (fun x hx => (hH x hx).1) fun x hx y hy k hk h => by
      have ha : Agree x y k := (restrict_eq_iff hy hx hk).1 h
      rcases zero_or_succ k hk with rfl | ⟨i, hi, rfl⟩
      · rw [(hH x hx).2.1, (hH y hy).2.1]
      · rw [(hH x hx).2.2 i hi, (hH y hy).2.2 i hi]
        exact hGa _ (hGR x hx) _ (hGR y hy) _ hk (hGa x hx y hy _ hk ha) i (mem_succ_self i)
  refine flip_no_I hF (e := e) (x := LI c s w) (y := w) (x' := LI c s (G w)) (y' := G w) hm ha
    (hpos0 w hw) (hpos0 _ (hGR w hw)) ?_ (fun n hn hp h0 => ?_) (fun n hn hp h0 => ?_)
    (hwin w hw).2 (hwin _ (hGR w hw)).2
  · rw [posAt, ← hHw, (hH w hw).2.1]; exact heκ _ hq
  · rw [posAt, hGv w hw n hn]
    exact hflip _ (value_mem (hL w hw) (ω_succ_closed hn)) hp h0
  · have : w ‘ (succ n) = δ ‘ ((LI c s (G w)) ‘ (succ n)) := by
      conv_lhs => rw [← hHw]
      rw [(hH w hw).2.2 n hn, hGv _ (hGR w hw) n hn]
    rw [posAt, this]
    exact hflip _ (value_mem (hL _ (hGR w hw)) (ω_succ_closed hn)) hp h0

/-- Two boards against a strategy of player II. -/
lemma flip_boards_II {F c t : M} (hF : IsFlipFamily F) {e κ P : M}
    (hκ : ∀ q, κ ‘ q ∈ (ω : M)) (heκ : ∀ q, IsPos q → e ‘ (κ ‘ q) = q)
    (hP' : ∀ p, p ∈ P ↔ ∃ k ∈ (ω : M), p = ⟨succ k, k⟩ₖ)
    (hwin : ∀ x ∈ (ω : M) ^ (ω : M), LII c t x ∈ (ω : M) ^ (ω : M) ∧ ¬ FlipWin e F x (LII c t x)) :
    False := by
  obtain ⟨δ, hδ, hflip⟩ := exists_flip_code hκ heκ 0
  have hq : IsPos (⟨1, ∅⟩ₖ : M) := ⟨1, ∅, rfl, one_mem_ω, by simp⟩
  have hL : ∀ x ∈ (ω : M) ^ (ω : M), LII c t x ∈ (ω : M) ^ (ω : M) := fun x hx => (hwin x hx).1
  have hcδ : ∀ y ∈ (ω : M) ^ (ω : M), compose y δ ∈ (ω : M) ^ (ω : M) := fun y hy =>
    compose_function hy hδ
  -- `G(x)` is the sequence of moves of player I on the other board
  let G : M → M := fun x => compose (LII c t x) δ
  have hGR : ∀ x ∈ (ω : M) ^ (ω : M), G x ∈ (ω : M) ^ (ω : M) := fun x hx => hcδ _ (hL x hx)
  have hGv : ∀ x ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), (G x) ‘ n = δ ‘ ((LII c t x) ‘ n) :=
    fun x hx n hn => value_compose (hL x hx) hδ hn
  have hGa : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ∀ k ∈ (ω : M), Agree x y k →
      Agree (G x) (G y) k := fun x hx y hy k hk h i hi => by
    have hiω := subset_omega_of_mem k hk i hi
    rw [hGv x hx i hiω, hGv y hy i hiω, LII_agree hx hy (hL x hx) (hL y hy) hk h i hi]
  let H : M → M := fun x => consR P (κ ‘ ⟨1, ∅⟩ₖ) (G (G x))
  have hH : ∀ x ∈ (ω : M) ^ (ω : M), H x ∈ (ω : M) ^ (ω : M) ∧ (H x) ‘ 0 = κ ‘ ⟨1, ∅⟩ₖ ∧
      ∀ k ∈ (ω : M), (H x) ‘ (succ k) = (G (G x)) ‘ k := fun x hx =>
    consR_spec hP' (hκ _) (hGR _ (hGR x hx))
  obtain ⟨x, hx, hHx⟩ := exists_fixed_real H (by unfold H G; clear * -; definability)
    (fun x hx => (hH x hx).1) fun x hx y hy k hk h => by
      have ha : Agree x y k := (restrict_eq_iff hy hx hk).1 h
      rcases zero_or_succ k hk with rfl | ⟨i, hi, rfl⟩
      · rw [(hH x hx).2.1, (hH y hy).2.1]
      · rw [(hH x hx).2.2 i hi, (hH y hy).2.2 i hi]
        exact hGa _ (hGR x hx) _ (hGR y hy) _ hk (hGa x hx y hy _ hk ha) i (mem_succ_self i)
  refine flip_no_II hF (e := e) (x := x) (y := LII c t x) (x' := G x) (y' := LII c t (G x))
    ?_ (fun n hn hp h0 => ?_) (fun n hn hp h0 => ?_) (hwin x hx).2 (hwin _ (hGR x hx)).2
  · rw [posAt, ← hHx, (hH x hx).2.1]; exact heκ _ hq
  · rw [posAt, hGv x hx n hn]
    exact hflip _ (value_mem (hL x hx) hn) hp h0
  · have : x ‘ (succ n) = δ ‘ ((LII c t (G x)) ‘ n) := by
      conv_lhs => rw [← hHx]
      rw [(hH x hx).2.2 n hn, hGv _ (hGR x hx) n hn]
    rw [posAt, this]
    exact hflip _ (value_mem (hL _ (hGR x hx)) hn) hp h0

/-- **There is no flip family** in a model of `AD`. -/
theorem AD.not_isFlipFamily (hM : M ⊨ ZF) (hAD : AD M) (F : M) : ¬ IsFlipFamily F := by
  intro hF
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  obtain ⟨e, κ, hκ, heκ⟩ := exists_pos_code (M := M)
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ×ˢ (ω : M))
    (fun p => ∃ k ∈ (ω : M), p = ⟨succ k, k⟩ₖ) (by clear * -; definability)
  have hP' : ∀ p, p ∈ P ↔ ∃ k ∈ (ω : M), p = ⟨succ k, k⟩ₖ := fun p => by
    rw [hP, and_iff_right_iff_imp]
    rintro ⟨k, hk, rfl⟩; exact kpair_mem_iff.2 ⟨ω_succ_closed hk, hk⟩
  rcases hAD.functional hM hc hci (FlipWin e F) (by clear * -; definability) with
    ⟨s, -, hwin⟩ | ⟨t, -, hwin⟩
  · exact flip_boards_I hF hκ heκ hP' hwin
  · exact flip_boards_II hF hκ heκ hP' hwin

end ADPlus
