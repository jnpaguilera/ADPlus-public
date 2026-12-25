import ADPlus.OrdinalDefinability
import ADPlus.Continuous
import ADPlus.NoWellorder

/-!
# A countable family of continuous functions closed under composition and strategies

The manuscript uses Turing reducibility and an enumeration of the oracle Turing machines. All that
is needed is a sequence `F` of *total* continuous functions `F_e` from the reals to the reals, coded
by a set, that contains the identity and is closed under composition, pairing, the projections
`nth j · n`, and the evaluation of strategies (`LI`, `LII`). Such a sequence is called a degree
system (`IsDegSys`); one exists (`exists_isDegSys`).

`x` is reducible to `y` if `x = F_e(y)` for some `e` (`RLe F x y`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Evaluation of strategies -/

lemma LI_mem {c s w : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hs : s ∈ (ω : M) ^ (ω : M))
    (hw : w ∈ (ω : M) ^ (ω : M)) : LI c s w ∈ (ω : M) ^ (ω : M) := by
  refine mem_function.intro (fun p hp => (mem_LI.1 hp).1) fun n hn => ?_
  have hv : s ‘ (c ‘ (w ↾ n)) ∈ (ω : M) :=
    value_mem hs (value_mem hc (restrict_mem_finSeq hw hn))
  refine ⟨_, mem_LI.2 ⟨by simp [hn, hv], n, rfl⟩, fun y hy => ?_⟩
  obtain ⟨-, m, hm⟩ := mem_LI.1 hy
  obtain ⟨rfl, h⟩ := kpair_iff.1 hm
  exact h

lemma LII_mem {c s w : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hs : s ∈ (ω : M) ^ (ω : M))
    (hw : w ∈ (ω : M) ^ (ω : M)) : LII c s w ∈ (ω : M) ^ (ω : M) := by
  refine mem_function.intro (fun p hp => (mem_LII.1 hp).1) fun n hn => ?_
  have hv : s ‘ (c ‘ (w ↾ (succ n))) ∈ (ω : M) :=
    value_mem hs (value_mem hc (restrict_mem_finSeq hw (ω_succ_closed hn)))
  refine ⟨_, mem_LII.2 ⟨by simp [hn, hv], n, rfl⟩, fun y hy => ?_⟩
  obtain ⟨-, m, hm⟩ := mem_LII.1 hy
  obtain ⟨rfl, h⟩ := kpair_iff.1 hm
  exact h

/-- Two moduli of continuity have a common bound. -/
lemma restrict_eq_of_subset {p q k l : M} (h : q ↾ l = p ↾ l) (hk : k ⊆ l) : q ↾ k = p ↾ k := by
  rw [← restrict_restrict_of_subset hk, h, restrict_restrict_of_subset hk]

lemma ContFn.LI {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) {L L' : M → M} (h : ContFn L)
    (h' : ContFn L') (hL' : ℒₛₑₜ-function₁ L') : ContFn (fun x => ADPlus.LI c (L x) (L' x)) :=
  ⟨fun x hx => LI_mem hc (h.mem x hx) (h'.mem x hx), fun p hp n hn => by
    obtain ⟨k, hk, hk'⟩ := h'.finite hL' hp n hn
    have hm := value_mem hc (restrict_mem_finSeq (h'.mem p hp) hn)
    obtain ⟨l, hl, hl'⟩ := h.cont p hp _ hm
    obtain ⟨m, hm, h₁, h₂⟩ := exists_nat_max hk hl
    refine ⟨m, hm, fun q hq hqp => ?_⟩
    rw [LI_digit (LI_mem hc (h.mem q hq) (h'.mem q hq)) hn,
        LI_digit (LI_mem hc (h.mem p hp) (h'.mem p hp)) hn,
      hk' q hq (restrict_eq_of_subset hqp h₁), hl' q hq (restrict_eq_of_subset hqp h₂)]⟩

lemma ContFn.LII {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) {L L' : M → M} (h : ContFn L)
    (h' : ContFn L') (hL' : ℒₛₑₜ-function₁ L') : ContFn (fun x => ADPlus.LII c (L x) (L' x)) :=
  ⟨fun x hx => LII_mem hc (h.mem x hx) (h'.mem x hx), fun p hp n hn => by
    obtain ⟨k, hk, hk'⟩ := h'.finite hL' hp _ (ω_succ_closed hn)
    have hm := value_mem hc (restrict_mem_finSeq (h'.mem p hp) (ω_succ_closed hn))
    obtain ⟨l, hl, hl'⟩ := h.cont p hp _ hm
    obtain ⟨m, hm, h₁, h₂⟩ := exists_nat_max hk hl
    refine ⟨m, hm, fun q hq hqp => ?_⟩
    rw [LII_digit (LII_mem hc (h.mem q hq) (h'.mem q hq)) hn,
      LII_digit (LII_mem hc (h.mem p hp) (h'.mem p hp)) hn,
      hk' q hq (restrict_eq_of_subset hqp h₁), hl' q hq (restrict_eq_of_subset hqp h₂)]⟩

/-! ### Degree systems -/

/-- The value of the `e`th function of the sequence `F` at the real `x`. -/
noncomputable def rev (F e x : M) : M := (F ‘ e) ‘ x

instance rev_definable : ℒₛₑₜ-function₃[M] rev := by unfold rev; definability

/-- `F` is a sequence of continuous functions on the reals with the closure properties listed above;
`j` is a coding of sequences of reals and `c` a coding of finite sequences of numbers. -/
structure IsDegSys (j c F : M) : Prop where
  coding : IsCoding j
  seq : c ∈ (ω : M) ^ finSeq (ω : M)
  inj : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t
  mem : ∀ e ∈ (ω : M), F ‘ e ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))
  cont : ∀ e ∈ (ω : M), ContFn (rev F e)
  id : ∃ k ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), rev F k x = x
  comp : ∀ e ∈ (ω : M), ∀ d ∈ (ω : M), ∃ k ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
    rev F k x = rev F e (rev F d x)
  pair : ∀ e ∈ (ω : M), ∀ d ∈ (ω : M), ∃ k ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
    rev F k x = rpair j (rev F e x) (rev F d x)
  nth : ∀ e ∈ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
    rev F k x = ADPlus.nth j (rev F e x) n
  LI : ∀ e ∈ (ω : M), ∀ d ∈ (ω : M), ∃ k ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
    rev F k x = ADPlus.LI c (rev F e x) (rev F d x)
  LII : ∀ e ∈ (ω : M), ∀ d ∈ (ω : M), ∃ k ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
    rev F k x = ADPlus.LII c (rev F e x) (rev F d x)

/-! ### Existence -/

/-- Functions from `ω` to `ω` that decode triples of numbers. -/
lemma exists_decode₃ : ∃ d₀ d₁ d₂ : M, (∀ e ∈ (ω : M), d₀ ‘ e ∈ (ω : M) ∧ d₁ ‘ e ∈ (ω : M) ∧
    d₂ ‘ e ∈ (ω : M)) ∧ ∀ i ∈ (ω : M), ∀ a ∈ (ω : M), ∀ b ∈ (ω : M), ∃ e ∈ (ω : M),
      d₀ ‘ e = i ∧ d₁ ‘ e = a ∧ d₂ ‘ e = b := by
  classical
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  have hjv : ∀ a ∈ (ω : M), ∀ b ∈ (ω : M), (j ‘ a) ‘ b ∈ (ω : M) := fun a ha b hb =>
    value_mem (value_mem hj.1 ha) hb
  -- the code of `⟨i, a, b⟩` is `j(i)(j(a)(b))`
  have hu : ∀ i ∈ (ω : M), ∀ a ∈ (ω : M), ∀ b ∈ (ω : M), ∀ i' ∈ (ω : M), ∀ a' ∈ (ω : M),
      ∀ b' ∈ (ω : M), (j ‘ i) ‘ ((j ‘ a) ‘ b) = (j ‘ i') ‘ ((j ‘ a') ‘ b') → i = i' ∧ a = a' ∧
          b = b' :=
    fun i hi a ha b hb i' hi' a' ha' b' hb' h => by
      obtain ⟨h₁, h₂⟩ := hj.2 i hi i' hi' _ (hjv a ha b hb) _ (hjv a' ha' b' hb') h
      exact ⟨h₁, hj.2 a ha a' ha' b hb b' hb' h₂⟩
  obtain ⟨T, hT⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ×ˢ ((ω : M) ×ˢ (ω : M))))
    (fun p => kpair.π₁ p = (j ‘ (kpair.π₁ (kpair.π₂ p))) ‘
      ((j ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))) ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
    (by clear * -; definability)
  have hT' : ∀ e i a b, ⟨e, ⟨i, ⟨a, b⟩ₖ⟩ₖ⟩ₖ ∈ T ↔
      (e ∈ (ω : M) ∧ i ∈ (ω : M) ∧ a ∈ (ω : M) ∧ b ∈ (ω : M)) ∧
      e = (j ‘ i) ‘ ((j ‘ a) ‘ b) := fun e i a b => by
    rw [hT]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  -- three partial functions, extended by `0`
  have ext : ∀ Q : M → M → Prop, (ℒₛₑₜ-relation Q) → (∀ e y y', Q e y → Q e y' → y = y') →
      (∀ e y, Q e y → y ∈ (ω : M)) → ∃ d : M, ∀ e ∈ (ω : M), d ‘ e ∈ (ω : M) ∧ ∀ y, Q e y →
          d ‘ e = y := by
    intro Q hQ hfun hω
    obtain ⟨d, hd⟩ := separation_exists ((ω : M) ×ˢ (ω : M)) (fun p => Q (kpair.π₁ p) (kpair.π₂ p) ∨
      ((¬ ∃ y, Q (kpair.π₁ p) y) ∧ kpair.π₂ p = 0)) (by clear * - hQ; definability)
    have hd' : ∀ e y, ⟨e, y⟩ₖ ∈ d ↔ (e ∈ (ω : M) ∧ y ∈ (ω : M)) ∧
        (Q e y ∨ ((¬ ∃ y, Q e y) ∧ y = 0)) :=
      fun e y => by rw [hd]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    have hdf : d ∈ (ω : M) ^ (ω : M) := by
      refine mem_function.intro (fun p hp => ((hd p).1 hp).1) fun e he => ?_
      by_cases h : ∃ y, Q e y
      · obtain ⟨y, hy⟩ := h
        refine ⟨y, (hd' _ _).2 ⟨⟨he, hω e y hy⟩, .inl hy⟩, fun y' h' => ?_⟩
        rcases ((hd' _ _).1 h').2 with h' | ⟨h', -⟩
        · exact hfun e _ _ h' hy
        · exact absurd ⟨y, hy⟩ h'
      · refine ⟨0, (hd' _ _).2 ⟨⟨he, zero_mem_ω⟩, .inr ⟨h, rfl⟩⟩, fun y' h' => ?_⟩
        rcases ((hd' _ _).1 h').2 with h' | ⟨-, h'⟩
        · exact absurd ⟨_, h'⟩ h
        · exact h'
    exact ⟨d, fun e he => ⟨value_mem hdf he, fun y hy =>
      value_eq hdf ((hd' _ _).2 ⟨⟨he, hω e y hy⟩, .inl hy⟩)⟩⟩
  obtain ⟨d₀, h₀⟩ := ext (fun e y => ∃ a b, ⟨e, ⟨y, ⟨a, b⟩ₖ⟩ₖ⟩ₖ ∈ T) (by clear * -; definability)
    (fun e y y' ⟨a, b, h⟩ ⟨a', b', h'⟩ => by
      obtain ⟨⟨-, h1, h2, h3⟩, h⟩ := (hT' _ _ _ _).1 h
      obtain ⟨⟨-, h1', h2', h3'⟩, h'⟩ := (hT' _ _ _ _).1 h'
      exact (hu _ h1 _ h2 _ h3 _ h1' _ h2' _ h3' (h.symm.trans h')).1)
    fun e y ⟨a, b, h⟩ => ((hT' _ _ _ _).1 h).1.2.1
  obtain ⟨d₁, h₁⟩ := ext (fun e y => ∃ i b, ⟨e, ⟨i, ⟨y, b⟩ₖ⟩ₖ⟩ₖ ∈ T) (by clear * -; definability)
    (fun e y y' ⟨a, b, h⟩ ⟨a', b', h'⟩ => by
      obtain ⟨⟨-, h1, h2, h3⟩, h⟩ := (hT' _ _ _ _).1 h
      obtain ⟨⟨-, h1', h2', h3'⟩, h'⟩ := (hT' _ _ _ _).1 h'
      exact (hu _ h1 _ h2 _ h3 _ h1' _ h2' _ h3' (h.symm.trans h')).2.1)
    fun e y ⟨a, b, h⟩ => ((hT' _ _ _ _).1 h).1.2.2.1
  obtain ⟨d₂, h₂⟩ := ext (fun e y => ∃ i a, ⟨e, ⟨i, ⟨a, y⟩ₖ⟩ₖ⟩ₖ ∈ T) (by clear * -; definability)
    (fun e y y' ⟨a, b, h⟩ ⟨a', b', h'⟩ => by
      obtain ⟨⟨-, h1, h2, h3⟩, h⟩ := (hT' _ _ _ _).1 h
      obtain ⟨⟨-, h1', h2', h3'⟩, h'⟩ := (hT' _ _ _ _).1 h'
      exact (hu _ h1 _ h2 _ h3 _ h1' _ h2' _ h3' (h.symm.trans h')).2.2)
    fun e y ⟨a, b, h⟩ => ((hT' _ _ _ _).1 h).1.2.2.2
  refine ⟨d₀, d₁, d₂, fun e he => ⟨(h₀ e he).1, (h₁ e he).1, (h₂ e he).1⟩, fun i hi a ha b hb => ?_⟩
  have he := hjv i hi _ (hjv a ha b hb)
  have ht := (hT' _ i a b).2 ⟨⟨he, hi, ha, hb⟩, rfl⟩
  exact ⟨_, he, (h₀ _ he).2 _ ⟨a, b, ht⟩, (h₁ _ he).2 _ ⟨i, b, ht⟩, (h₂ _ he).2 _ ⟨i, a, ht⟩⟩

end ADPlus
