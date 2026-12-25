import ADPlus.SmallSets
import ADPlus.FlipSets

/-!
# The reals cannot be wellordered under `AD`

Suppose the subsets of `ω` have an injection into the ordinals. In each class of sets that differ
only at finitely many places choose the least member `b`. The sets `a` that differ from the chosen
member of their class at an even number of places form a flip family, which contradicts
`AD.not_isFlipFamily`.

The parity is computed by recursion along `ω`: `Even₂ a b n` says that `a` and `b` differ at an even
number of places below `n`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `w ∩ (n + 1)` consists of those `k ≤ n` such that `a` and `b` differ at an even number of places
below `k`. -/
def ParityBelow (a b w n : M) : Prop :=
  0 ∈ w ∧ ∀ k ∈ n, (succ k ∈ w ↔ (k ∈ w ↔ (k ∈ a ↔ k ∈ b)))

instance parityBelow_definable : ℒₛₑₜ-relation₄[M] ParityBelow :=
    by unfold ParityBelow; definability

/-- `a` and `b` differ at an even number of places below `n`. -/
def Even₂ (a b n : M) : Prop := ∃ w, ParityBelow a b w n ∧ n ∈ w

instance even₂_definable : ℒₛₑₜ-relation₃[M] Even₂ := by unfold Even₂; definability

lemma ParityBelow.mono {a b w n m : M} (h : ParityBelow a b w n) (hm : m ⊆ n) :
    ParityBelow a b w m := ⟨h.1, fun k hk => h.2 k (hm k hk)⟩

lemma parityBelow_unique {a b w w' : M} : ∀ n ∈ (ω : M), ParityBelow a b w n →
    ParityBelow a b w' n →
    (n ∈ w ↔ n ∈ w') := by
  apply naturalNumber_induction
  · definability
  · exact fun h h' => iff_of_true h.1 h'.1
  · intro n _ ih h h'
    have hs : n ⊆ succ n := fun x hx => mem_succ_iff.2 (.inr hx)
    rw [h.2 n (mem_succ_self n), h'.2 n (mem_succ_self n), ih (h.mono hs) (h'.mono hs)]

lemma exists_parityBelow {a b : M} : ∀ n ∈ (ω : M), ∃ w, ParityBelow a b w n := by
  apply naturalNumber_induction
  · definability
  · exact ⟨{0}, by simp, fun k hk => absurd hk (by simp [zero_def])⟩
  · rintro n hn ⟨w, h0, hw⟩
    -- decide `n + 1` and keep the smaller numbers
    obtain ⟨w', hw'⟩ := separation_exists (succ (succ n)) (fun k => (k ∈ succ n ∧ k ∈ w) ∨
      (k = succ n ∧ (n ∈ w ↔ (n ∈ a ↔ n ∈ b)))) (by clear * -; definability)
    have hno := IsOrdinal.nat hn
    have hlow : ∀ k ∈ succ n, (k ∈ w' ↔ k ∈ w) := fun k hk => by
      rw [hw']
      constructor
      · rintro ⟨-, ⟨-, h⟩ | ⟨rfl, -⟩⟩
        · exact h
        · exact absurd hk (mem_irrefl _)
      · exact fun h => ⟨mem_succ_iff.2 (.inr hk), .inl ⟨hk, h⟩⟩
    have h0n : (0 : M) ∈ succ n := by
      have : IsOrdinal (succ n) := hno.succ
      exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨n, mem_succ_self n⟩
    refine ⟨w', (hlow 0 h0n).2 h0, fun k hk => ?_⟩
    rw [hlow k hk]
    rcases mem_succ_iff.1 hk with rfl | hk
    · rw [hw']
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
        · exact absurd h (mem_irrefl _)
        · exact h
      · exact fun h => ⟨mem_succ_self _, .inr ⟨rfl, h⟩⟩
    · rw [hlow (succ k) ?_, hw k hk]
      have : IsOrdinal k := .of_mem hk
      have : IsOrdinal (succ k) := IsOrdinal.succ
      exact mem_succ_iff.2 (IsOrdinal.subset_iff.1 fun x hx => by
        rcases mem_succ_iff.1 hx with rfl | hx
        · exact hk
        · exact hno.transitive _ hk _ hx)

lemma even₂_zero (a b : M) : Even₂ a b 0 := by
  obtain ⟨w, hw⟩ := exists_parityBelow (a := a) (b := b) 0 zero_mem_ω
  exact ⟨w, hw, hw.1⟩

lemma even₂_succ {a b n : M} (hn : n ∈ (ω : M)) :
    Even₂ a b (succ n) ↔ (Even₂ a b n ↔ (n ∈ a ↔ n ∈ b)) := by
  obtain ⟨w, hw⟩ := exists_parityBelow (a := a) (b := b) (succ n) (ω_succ_closed hn)
  have hw' := hw.mono (m := n) fun x hx => mem_succ_iff.2 (.inr hx)
  have h₁ : Even₂ a b (succ n) ↔ succ n ∈ w :=
    ⟨fun ⟨v, hv, h⟩ => (parityBelow_unique _ (ω_succ_closed hn) hv hw).1 h, fun h => ⟨w, hw, h⟩⟩
  have h₂ : Even₂ a b n ↔ n ∈ w :=
    ⟨fun ⟨v, hv, h⟩ => (parityBelow_unique _ hn hv hw').1 h, fun h => ⟨w, hw', h⟩⟩
  rw [h₁, h₂]
  exact hw.2 n (mem_succ_self n)

/-- `a` and `b` agree at all sufficiently large numbers. -/
def AlmostEq (a b : M) : Prop := ∃ k ∈ (ω : M), ∀ n ∈ (ω : M), k ⊆ n → (n ∈ a ↔ n ∈ b)

instance almostEq_definable : ℒₛₑₜ-relation[M] AlmostEq := by unfold AlmostEq; definability

/-- `a` and `b` differ at finitely many places, and at an even number of them. -/
def EvenDiff (a b : M) : Prop := ∃ k ∈ (ω : M), ∀ n ∈ (ω : M), k ⊆ n → Even₂ a b n

instance evenDiff_definable : ℒₛₑₜ-relation[M] EvenDiff := by unfold EvenDiff; definability

lemma nat_subset_or {k n : M} (hk : k ∈ (ω : M)) (hn : n ∈ (ω : M)) : k ⊆ n ∨ n ∈ k := by
  have := IsOrdinal.nat hk
  have := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := n) (β := k) with h | h | h
  · exact .inr h
  · exact .inl (h ▸ subset_refl _)
  · exact .inl (IsOrdinal.nat hn |>.transitive _ h)

/-- The larger of two natural numbers. -/
lemma exists_nat_max {k l : M} (hk : k ∈ (ω : M)) (hl : l ∈ (ω : M)) :
    ∃ m ∈ (ω : M), k ⊆ m ∧ l ⊆ m := by
  rcases nat_subset_or hk hl with h | h
  · exact ⟨l, hl, h, subset_refl _⟩
  · exact ⟨k, hk, subset_refl _, (IsOrdinal.nat hk).transitive _ h⟩

/-- Beyond a place where `a` and `b` agree from then on, the parity is constant. -/
lemma even₂_const {a b k : M} (hk : k ∈ (ω : M))
    (h : ∀ n ∈ (ω : M), k ⊆ n → (n ∈ a ↔ n ∈ b)) :
    ∀ n ∈ (ω : M), k ⊆ n → (Even₂ a b n ↔ Even₂ a b k) := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro hk0
    rw [show k = 0 from subset_antisymm hk0 (by simp [zero_def])]
  · intro n hn ih hkn
    rcases nat_subset_or hk hn with h' | h'
    · rw [even₂_succ hn, ih h']
      exact ⟨fun hh => hh.2 (h n hn h'), fun hh => iff_of_true hh (h n hn h')⟩
    · rw [show k = succ n from subset_antisymm hkn fun x hx => by
        rcases mem_succ_iff.1 hx with rfl | hx
        · exact h'
        · exact (IsOrdinal.nat hk).transitive _ h' _ hx]

/-- If the set of reals has an injection into an ordinal, so does the power set of `ω`. -/
lemma WO.power_omega (hwo : WO ((ω : M) ^ (ω : M))) : WO (℘ (ω : M)) := by
  classical
  let F : M → M := fun a => {p ∈ (ω : M) ×ˢ (ω : M) ; ∃ n, (n ∈ a ∧ p = ⟨n, 1⟩ₖ)
      ∨ (n ∉ a ∧ p = ⟨n, 0⟩ₖ)}
  have hF : ∀ a p, p ∈ F a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      ∃ n, (n ∈ a ∧ p = ⟨n, 1⟩ₖ) ∨ (n ∉ a ∧ p = ⟨n, 0⟩ₖ) := fun a p => by simp only [F, mem_sep_iff]
  have hFd : ℒₛₑₜ-function₁ F := by
    have : ℒₛₑₜ-relation (fun y a : M => ∀ p, p ∈ y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      ∃ n, (n ∈ a ∧ p = ⟨n, 1⟩ₖ) ∨ (n ∉ a ∧ p = ⟨n, 0⟩ₖ)) := by definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hF]
    exact Iff.rfl
  have h1 : ∀ a, ∀ n ∈ (ω : M), (⟨n, 1⟩ₖ ∈ F a ↔ n ∈ a) := fun a n hn => by
    rw [hF]
    constructor
    · rintro ⟨-, m, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · obtain ⟨rfl, -⟩ := kpair_iff.1 h'; exact h
      · exact absurd (kpair_iff.1 h').2 one_ne_zero
    · exact fun h => ⟨by simp [hn], n, .inl ⟨h, rfl⟩⟩
  refine hwo.of_injection F hFd fun a ha => ⟨?_, fun b hb hab => ?_⟩
  · refine mem_function.intro (fun p hp => ((hF a p).1 hp).1) fun n hn => ?_
    by_cases h : n ∈ a
    · refine ⟨1, (hF _ _).2 ⟨by simp [hn], n, .inl ⟨h, rfl⟩⟩, fun y hy => ?_⟩
      obtain ⟨-, m, ⟨-, h'⟩ | ⟨h₂, h'⟩⟩ := (hF _ _).1 hy
      · exact (kpair_iff.1 h').2
      · exact absurd ((kpair_iff.1 h').1 ▸ h) h₂
    · refine ⟨0, (hF _ _).2 ⟨by simp [hn], n, .inr ⟨h, rfl⟩⟩, fun y hy => ?_⟩
      obtain ⟨-, m, ⟨h₂, h'⟩ | ⟨-, h'⟩⟩ := (hF _ _).1 hy
      · exact absurd ((kpair_iff.1 h').1 ▸ h₂) h
      · exact (kpair_iff.1 h').2
  · ext n
    constructor
    · intro hn
      have hnω := mem_power_iff.1 ha n hn
      exact (h1 b n hnω).1 (hab ▸ (h1 a n hnω).2 hn)
    · intro hn
      have hnω := mem_power_iff.1 hb n hn
      exact (h1 a n hnω).1 (hab ▸ (h1 b n hnω).2 hn)

/-- Inserting `k` into `a` does not change the parities up to `k`, and reverses them beyond `k`. -/
lemma even₂_insert {a b k : M} (hk : k ∈ (ω : M)) (hka : k ∉ a) :
    ∀ n ∈ (ω : M), (n ⊆ k → (Even₂ (insert k a) b n ↔ Even₂ a b n)) ∧
      (k ∈ n → (Even₂ (insert k a) b n ↔ ¬ Even₂ a b n)) := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact ⟨fun _ => iff_of_true (even₂_zero _ _) (even₂_zero _ _), fun h =>
      absurd h (by simp [zero_def])⟩
  · intro n hn ih
    have hko := IsOrdinal.nat hk
    have hno := IsOrdinal.nat hn
    constructor
    · intro hnk
      have hnk' : n ∈ k := hnk n (mem_succ_self n)
      have : n ≠ k := fun h => mem_irrefl k (h ▸ hnk')
      rw [even₂_succ hn, even₂_succ hn, ih.1 (hko.transitive _ hnk'), mem_insert, or_iff_right this]
    · intro hkn
      rcases mem_succ_iff.1 hkn with rfl | hkn
      · rw [even₂_succ hn, even₂_succ hn, ih.1 (subset_refl _)]
        simp only [mem_insert, true_or, true_iff, hka, false_iff]
        tauto
      · have : n ≠ k := fun h => mem_irrefl k (h ▸ hkn)
        rw [even₂_succ hn, even₂_succ hn, ih.2 hkn, mem_insert, or_iff_right this]
        tauto

/-- **Under `AD` there is no injection of the set of reals into an ordinal.** -/
theorem AD.not_wo_reals (hM : M ⊨ ZF) (hAD : AD M) : ¬ WO ((ω : M) ^ (ω : M)) := by
  classical
  intro hwo
  have hP := hwo.power_omega
  obtain ⟨γ, hγ, i, hi⟩ := hP
  -- `b` is the least member of the class of `a`
  let Lst : M → M → Prop := fun a b =>
    b ∈ ℘ (ω : M) ∧ AlmostEq a b ∧ ∀ c ∈ ℘ (ω : M), AlmostEq a c → i ‘ c ∉ i ‘ b
  have hLd : ℒₛₑₜ-relation Lst := by unfold Lst; clear * -; definability
  obtain ⟨F, hF⟩ := separation_exists (℘ (ω : M)) (fun a => ∃ b, Lst a b ∧ EvenDiff a b)
    (by clear * - hLd; definability)
  refine hAD.not_isFlipFamily hM F fun a ha k hk hka => ?_
  have hrefl : AlmostEq a a := ⟨0, zero_mem_ω, fun _ _ _ => Iff.rfl⟩
  -- inserting one number does not change the class
  have hcls : ∀ b, AlmostEq (insert k a) b ↔ AlmostEq a b := by
    have hbig : ∀ n, succ k ⊆ n → (n ∈ insert k a ↔ n ∈ a) := fun n hn => by
      rw [mem_insert]
      refine or_iff_right ?_
      rintro rfl
      exact mem_irrefl n (hn n (mem_succ_self n))
    intro b
    constructor <;> rintro ⟨l, hl, h⟩ <;>
    · obtain ⟨m, hm, h₁, h₂⟩ := exists_nat_max hl (ω_succ_closed hk)
      refine ⟨m, hm, fun n hn hmn => ?_⟩
      have := h n hn (subset_trans h₁ hmn)
      rw [hbig n (subset_trans h₂ hmn)] at *
      exact this
  have hL : ∀ b, Lst (insert k a) b ↔ Lst a b := fun b => by simp only [Lst, hcls]
  obtain ⟨b, hb⟩ : ∃ b, Lst a b := by
    obtain ⟨S, hS⟩ := separation_exists (℘ (ω : M)) (fun c => AlmostEq a c)
        (by clear * -; definability)
    obtain ⟨b, hb, hmin⟩ := exists_least_value (S := S) (fun c => i ‘ c)
        (by clear * -; definability)
      (fun c hc => IsOrdinal.of_mem (hi c ((hS c).1 hc).1).1)
          ⟨a, (hS a).2 ⟨mem_power_iff.2 ha, hrefl⟩⟩
    exact ⟨b, ((hS b).1 hb).1, ((hS b).1 hb).2, fun c hc hac => hmin c ((hS c).2 ⟨hc, hac⟩)⟩
  have hbu : ∀ b', Lst a b' → b' = b := fun b' hb' => by
    have := IsOrdinal.of_mem (hi b hb.1).1
    have := IsOrdinal.of_mem (hi b' hb'.1).1
    rcases IsOrdinal.mem_trichotomy (α := i ‘ b') (β := i ‘ b) with h | h | h
    · exact absurd h (hb.2.2 b' hb'.1 hb'.2.1)
    · exact (hi b' hb'.1).2 b hb.1 h
    · exact absurd h (hb'.2.2 b hb.1 hb.2.1)
  have hmem : ∀ c ∈ ℘ (ω : M), (∀ b', Lst c b' ↔ Lst a b') → (c ∈ F ↔ EvenDiff c b) :=
      fun c hc h => by
    rw [hF]
    constructor
    · rintro ⟨-, b', h₁, h₂⟩; exact hbu b' ((h b').1 h₁) ▸ h₂
    · exact fun h' => ⟨hc, b, (h b).2 hb, h'⟩
  have hka' : insert k a ∈ ℘ (ω : M) := mem_power_iff.2 fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact hk
    · exact ha x hx
  rw [hmem a (mem_power_iff.2 ha) fun _ => Iff.rfl, hmem _ hka' hL]
  have hpar := even₂_insert (b := b) hk hka
  obtain ⟨l, hl, hal⟩ := hb.2.1
  have hc := even₂_const hl hal
  constructor
  · rintro ⟨m, hm, h⟩ ⟨m', hm', h'⟩
    obtain ⟨q, hq, h₁, h₂⟩ := exists_nat_max hm hm'
    obtain ⟨r, hr, h₃, h₄⟩ := exists_nat_max hq (ω_succ_closed hk)
    exact ((hpar r hr).2 (h₄ k (mem_succ_self k))).1 (h' r hr (subset_trans h₂ h₃))
      (h r hr (subset_trans h₁ h₃))
  · intro hcon
    refine ⟨l, hl, fun n hn hln => (hc n hn hln).2 ?_⟩
    by_contra hne
    obtain ⟨q, hq, h₁, h₂⟩ := exists_nat_max hl (ω_succ_closed hk)
    exact hcon ⟨q, hq, fun n hn hqn => ((hpar n hn).2 (hqn k (h₂ k (mem_succ_self k)))).2 fun h =>
      hne ((hc n hn (subset_trans h₁ hqn)).1 h)⟩

end ADPlus
