import ADPlus.CodingLemma
import ADPlus.MartinMonk

/-!
# Continuous operations on the reals

`ContFn L` says that the operation `L` maps reals to reals and that each digit of `L x` depends on
finitely many digits of `x`. If `L` is definable and `A = {x : L x ∈ B}`, then `A` is Wadge
reducible to `B` (`ContFn.wle`). The class of these operations contains the constants, the identity
and the projections `nth j · n`, and is closed under composition and under the pairing `rpair j`.

`rpair j a b` is a real `z` with `nth j z 0 = a` and `nth j z 1 = b`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `L` maps reals to reals, and each digit of `L p` depends on finitely many digits of `p`. -/
structure ContFn (L : M → M) : Prop where
  mem : ∀ x ∈ (ω : M) ^ (ω : M), L x ∈ (ω : M) ^ (ω : M)
  cont : ∀ p ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ (ω : M) ^ (ω : M),
    q ↾ k = p ↾ k → (L q) ‘ n = (L p) ‘ n

lemma ContFn.wle {A B : M} {L : M → M} (h : ContFn L) (hL : ℒₛₑₜ-function₁ L)
    (hA : ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ B) : WLE A B :=
  wle_of_function L hL h.mem h.cont hA

lemma ContFn.id : ContFn (fun x : M => x) := ⟨fun _ hx => hx, fun _ hp n hn =>
  ⟨succ n, ω_succ_closed hn, fun _ hq h =>
    (restrict_eq_iff hp hq (ω_succ_closed hn)).1 h n (mem_succ_self n)⟩⟩

lemma ContFn.const {c : M} (hc : c ∈ (ω : M) ^ (ω : M)) : ContFn (fun _ : M => c) :=
  ⟨fun _ _ => hc, fun _ _ _ _ => ⟨0, zero_mem_ω, fun _ _ _ => rfl⟩⟩

/-- Finitely many digits of `L p` depend on finitely many digits of `p`. -/
lemma ContFn.finite {L : M → M} (h : ContFn L) (hL : ℒₛₑₜ-function₁ L) {p : M}
    (hp : p ∈ (ω : M) ^ (ω : M)) : ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ (ω : M) ^ (ω : M),
      q ↾ k = p ↾ k → (L q) ↾ n = (L p) ↾ n := by
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M) ^ (ω : M)) L hL h.mem
  have hv : ∀ x ∈ (ω : M) ^ (ω : M), f ‘ x = L x := fun x hx =>
    value_eq hf ((hfr _ _).2 ⟨hx, rfl⟩)
  have hc : Cont f := fun p hp n hn => by
    obtain ⟨k, hk, h⟩ := h.cont p hp n hn
    exact ⟨k, hk, fun q hq hqp => by rw [hv q hq, hv p hp]; exact h q hq hqp⟩
  intro n hn
  obtain ⟨k, hk, h⟩ := hc.finite hf hp n hn
  exact ⟨k, hk, fun q hq hqp => by rw [← hv q hq, ← hv p hp]; exact h q hq hqp⟩

lemma ContFn.comp {L L' : M → M} (h' : ContFn L') (h : ContFn L) (hL : ℒₛₑₜ-function₁ L) :
    ContFn (fun x => L' (L x)) :=
  ⟨fun x hx => h'.mem _ (h.mem x hx), fun p hp n hn => by
    obtain ⟨k, hk, hk'⟩ := h'.cont (L p) (h.mem p hp) n hn
    obtain ⟨l, hl, hl'⟩ := h.finite hL hp k hk
    exact ⟨l, hl, fun q hq hqp => hk' _ (h.mem q hq) (hl' q hq hqp)⟩⟩

lemma nth_digit {j z n k : M} (hj : IsCoding j) (hz : z ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M))
    (hk : k ∈ (ω : M)) : (nth j z n) ‘ k = z ‘ ((j ‘ n) ‘ k) := by
  rw [nth, value_compose (value_mem hj.1 hn) hz hk]

lemma ContFn.nth {j n : M} (hj : IsCoding j) (hn : n ∈ (ω : M)) : ContFn (fun z : M => nth j z n) :=
  ⟨fun _ hz => nth_mem hj hz hn, fun p hp k hk => by
    have hm : (j ‘ n) ‘ k ∈ (ω : M) := value_mem (value_mem hj.1 hn) hk
    refine ⟨succ ((j ‘ n) ‘ k), ω_succ_closed hm, fun q hq h => ?_⟩
    rw [nth_digit hj hq hn hk, nth_digit hj hp hn hk]
    exact (restrict_eq_iff hp hq (ω_succ_closed hm)).1 h _ (mem_succ_self _)⟩

/-- The real `z` with `nth j z 0 = a`, `nth j z 1 = b` and all other digits `0`. -/
noncomputable def rpair (j a b : M) : M := {p ∈ (ω : M) ×ˢ (ω : M) ;
  (∃ k ∈ (ω : M), p = ⟨(j ‘ 0) ‘ k, a ‘ k⟩ₖ) ∨ (∃ k ∈ (ω : M), p = ⟨(j ‘ 1) ‘ k, b ‘ k⟩ₖ) ∨
    ∃ m, p = ⟨m, 0⟩ₖ ∧ ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k}

lemma mem_rpair_iff {j a b p : M} : p ∈ rpair j a b ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    ((∃ k ∈ (ω : M), p = ⟨(j ‘ 0) ‘ k, a ‘ k⟩ₖ) ∨ (∃ k ∈ (ω : M), p = ⟨(j ‘ 1) ‘ k, b ‘ k⟩ₖ) ∨
      ∃ m, p = ⟨m, 0⟩ₖ ∧ ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k) := by
  simp only [rpair, mem_sep_iff]

instance rpair_definable : ℒₛₑₜ-function₃[M] rpair := by
  have : ℒₛₑₜ-relation₄[M] (fun z j a b => ∀ p, p ∈ z ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    ((∃ k ∈ (ω : M), p = ⟨(j ‘ 0) ‘ k, a ‘ k⟩ₖ) ∨ (∃ k ∈ (ω : M), p = ⟨(j ‘ 1) ‘ k, b ‘ k⟩ₖ) ∨
      ∃ m, p = ⟨m, 0⟩ₖ ∧ ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k)) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_rpair_iff]
  exact Iff.rfl

section rpair

variable {j a b : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M)) (hb : b ∈ (ω : M) ^ (ω : M))

include hj ha hb

lemma rpair_mem : rpair j a b ∈ (ω : M) ^ (ω : M) := by
  have h₀ : ∀ k ∈ (ω : M), (j ‘ 0) ‘ k ∈ (ω : M) := fun k hk =>
    value_mem (value_mem hj.1 zero_mem_ω) hk
  have h₁ : ∀ k ∈ (ω : M), (j ‘ 1) ‘ k ∈ (ω : M) := fun k hk =>
    value_mem (value_mem hj.1 one_mem_ω) hk
  refine mem_function.intro (fun p hp => (mem_rpair_iff.1 hp).1) fun m hm => ?_
  -- the value at `m` in each of the three cases
  have key : ∀ y, ⟨m, y⟩ₖ ∈ rpair j a b ↔ y ∈ (ω : M) ∧
      ((∃ k ∈ (ω : M), m = (j ‘ 0) ‘ k ∧ y = a ‘ k) ∨ (∃ k ∈ (ω : M), m = (j ‘ 1) ‘ k ∧ y = b ‘ k) ∨
        (y = 0 ∧ ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k)) := fun y => by
    rw [mem_rpair_iff, kpair_mem_iff]
    simp only [kpair_iff, hm, true_and]
    refine and_congr_right fun _ => or_congr_right (or_congr_right ⟨?_, fun h =>
        ⟨m, ⟨rfl, h.1⟩, h.2⟩⟩)
    rintro ⟨m', ⟨rfl, h⟩, h'⟩; exact ⟨h, h'⟩
  by_cases c₀ : ∃ k ∈ (ω : M), m = (j ‘ 0) ‘ k
  · obtain ⟨k, hk, rfl⟩ := c₀
    refine ⟨a ‘ k, (key _).2 ⟨value_mem ha hk, .inl ⟨k, hk, rfl, rfl⟩⟩, fun y hy => ?_⟩
    rcases ((key y).1 hy).2 with ⟨l, hl, h, rfl⟩ | ⟨l, hl, h, -⟩ | ⟨-, h⟩
    · rw [(hj.2 0 zero_mem_ω 0 zero_mem_ω k hk l hl h).2]
    · exact absurd (hj.2 0 zero_mem_ω 1 one_mem_ω k hk l hl h).1.symm one_ne_zero
    · exact absurd rfl (h k hk).1
  · by_cases c₁ : ∃ k ∈ (ω : M), m = (j ‘ 1) ‘ k
    · obtain ⟨k, hk, rfl⟩ := c₁
      refine ⟨b ‘ k, (key _).2 ⟨value_mem hb hk, .inr (.inl ⟨k, hk, rfl, rfl⟩)⟩, fun y hy => ?_⟩
      rcases ((key y).1 hy).2 with ⟨l, hl, h, -⟩ | ⟨l, hl, h, rfl⟩ | ⟨-, h⟩
      · exact absurd ⟨l, hl, h⟩ c₀
      · rw [(hj.2 1 one_mem_ω 1 one_mem_ω k hk l hl h).2]
      · exact absurd rfl (h k hk).2
    · refine ⟨0, (key _).2 ⟨zero_mem_ω, .inr (.inr ⟨rfl, fun k hk =>
        ⟨fun h => c₀ ⟨k, hk, h⟩, fun h => c₁ ⟨k, hk, h⟩⟩⟩)⟩, fun y hy => ?_⟩
      rcases ((key y).1 hy).2 with ⟨l, hl, h, -⟩ | ⟨l, hl, h, -⟩ | ⟨h, -⟩
      · exact absurd ⟨l, hl, h⟩ c₀
      · exact absurd ⟨l, hl, h⟩ c₁
      · exact h

lemma rpair_digit₀ {k : M} (hk : k ∈ (ω : M)) : (rpair j a b) ‘ ((j ‘ 0) ‘ k) = a ‘ k :=
  value_eq (rpair_mem hj ha hb) (mem_rpair_iff.2 ⟨kpair_mem_iff.2
    ⟨value_mem (value_mem hj.1 zero_mem_ω) hk, value_mem ha hk⟩, .inl ⟨k, hk, rfl⟩⟩)

lemma rpair_digit₁ {k : M} (hk : k ∈ (ω : M)) : (rpair j a b) ‘ ((j ‘ 1) ‘ k) = b ‘ k :=
  value_eq (rpair_mem hj ha hb) (mem_rpair_iff.2 ⟨kpair_mem_iff.2
    ⟨value_mem (value_mem hj.1 one_mem_ω) hk, value_mem hb hk⟩, .inr (.inl ⟨k, hk, rfl⟩)⟩)

lemma rpair_digit₂ {m : M} (hm : m ∈ (ω : M))
    (h : ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k) : (rpair j a b) ‘ m = 0 :=
  value_eq (rpair_mem hj ha hb) (mem_rpair_iff.2 ⟨kpair_mem_iff.2 ⟨hm, zero_mem_ω⟩,
    .inr (.inr ⟨m, rfl, h⟩)⟩)

@[simp] lemma nth_rpair₀ : nth j (rpair j a b) 0 = a :=
  play_ext (nth_mem hj (rpair_mem hj ha hb) zero_mem_ω) ha fun k hk => by
    rw [nth_digit hj (rpair_mem hj ha hb) zero_mem_ω hk, rpair_digit₀ hj ha hb hk]

@[simp] lemma nth_rpair₁ : nth j (rpair j a b) 1 = b :=
  play_ext (nth_mem hj (rpair_mem hj ha hb) one_mem_ω) hb fun k hk => by
    rw [nth_digit hj (rpair_mem hj ha hb) one_mem_ω hk, rpair_digit₁ hj ha hb hk]

end rpair

/-- Pairing preserves continuity. -/
lemma ContFn.rpair {j : M} (hj : IsCoding j) {L L' : M → M} (h : ContFn L) (h' : ContFn L') :
    ContFn (fun x => rpair j (L x) (L' x)) :=
  ⟨fun x hx => rpair_mem hj (h.mem x hx) (h'.mem x hx), fun p hp m hm => by
    by_cases c₀ : ∃ k ∈ (ω : M), m = (j ‘ 0) ‘ k
    · obtain ⟨k, hk, rfl⟩ := c₀
      obtain ⟨l, hl, hl'⟩ := h.cont p hp k hk
      refine ⟨l, hl, fun q hq hqp => ?_⟩
      rw [rpair_digit₀ hj (h.mem q hq) (h'.mem q hq) hk, rpair_digit₀ hj (h.mem p hp) (h'.mem p hp)
          hk,
        hl' q hq hqp]
    by_cases c₁ : ∃ k ∈ (ω : M), m = (j ‘ 1) ‘ k
    · obtain ⟨k, hk, rfl⟩ := c₁
      obtain ⟨l, hl, hl'⟩ := h'.cont p hp k hk
      refine ⟨l, hl, fun q hq hqp => ?_⟩
      rw [rpair_digit₁ hj (h.mem q hq) (h'.mem q hq) hk, rpair_digit₁ hj (h.mem p hp) (h'.mem p hp)
          hk,
        hl' q hq hqp]
    have hn : ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k := fun k hk =>
      ⟨fun h => c₀ ⟨k, hk, h⟩, fun h => c₁ ⟨k, hk, h⟩⟩
    exact ⟨0, zero_mem_ω, fun q hq _ => by
      rw [rpair_digit₂ hj (h.mem q hq) (h'.mem q hq) hm hn,
        rpair_digit₂ hj (h.mem p hp) (h'.mem p hp) hm hn]⟩⟩

/-! ### Diagonalization -/

/-- The preimage of `C` under the continuous function coded by the real `r`. -/
noncomputable def cpre (e r C : M) : M := pre (subsetOf e modSet r) C

instance cpre_definable : ℒₛₑₜ-function₃[M] cpre := by unfold cpre; definability

lemma WLE.exists_cpre {e A C : M} (he : IsEnum e (modSet : M)) (h : WLE A C) :
    ∃ r ∈ (ω : M) ^ (ω : M), A = cpre e r C := by
  obtain ⟨S, hS, rfl⟩ := h.exists_pre
  obtain ⟨r, hr, rfl⟩ := exists_subsetOf he hS
  exact ⟨r, hr, rfl⟩

/-- A set of reals that is reducible neither to `C` nor to its complement. The first real coded by
`x` decides between the two, and the second is the code of a function against which one
diagonalizes. -/
noncomputable def diag (j e C : M) : M := {x ∈ (ω : M) ^ (ω : M) ;
  (tag j x = 0 ∧ x ∉ cpre e (nth j x 1) C) ∨
    (tag j x = 1 ∧ x ∉ cpre e (nth j x 1) (((ω : M) ^ (ω : M)) \ C))}

lemma mem_diag_iff {j e C x : M} : x ∈ diag j e C ↔ x ∈ (ω : M) ^ (ω : M) ∧
    ((tag j x = 0 ∧ x ∉ cpre e (nth j x 1) C) ∨
      (tag j x = 1 ∧ x ∉ cpre e (nth j x 1) (((ω : M) ^ (ω : M)) \ C))) := by
  simp only [diag, mem_sep_iff]

instance diag_definable : ℒₛₑₜ-function₃[M] diag := by
  have : ℒₛₑₜ-relation₄[M] (fun a j e C => ∀ x, x ∈ a ↔ x ∈ (ω : M) ^ (ω : M) ∧
    ((tag j x = 0 ∧ x ∉ cpre e (nth j x 1) C) ∨
      (tag j x = 1 ∧ x ∉ cpre e (nth j x 1) (((ω : M) ^ (ω : M)) \ C)))) := by
    refine .all (.biconditional ?_ (.and ?_ (.or (.and ?_ ?_) (.and ?_ ?_)))) <;> definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_diag_iff]
  exact Iff.rfl

lemma not_diag_wle {j e C : M} (hj : IsCoding j) (he : IsEnum e (modSet : M)) :
    ¬ WLE (diag j e C) C ∧ ¬ WLE (diag j e C) (((ω : M) ^ (ω : M)) \ C) := by
  constructor <;> intro h <;> obtain ⟨r, hr, h⟩ := h.exists_cpre he
  · obtain ⟨x, hx, h₀, h₁, -⟩ := exists_tagged hj zero_mem_ω hr hr
    have : x ∈ diag j e C ↔ x ∉ diag j e C := by
      conv_lhs => rw [mem_diag_iff]
      rw [h₀, h₁, ← h]; simp [hx, FFL.FirstOrder.SetTheory.one_ne_zero.symm]
    tauto
  · obtain ⟨x, hx, h₀, h₁, -⟩ := exists_tagged hj one_mem_ω hr hr
    have : x ∈ diag j e C ↔ x ∉ diag j e C := by
      conv_lhs => rw [mem_diag_iff]
      rw [h₀, h₁, ← h]; simp [hx]
    tauto

/-- **Under `AD`, every set `C` of reals lies strictly below `diag j e C` in the Wadge order.** -/
theorem AD.wlt_diag (hM : M ⊨ ZF) (hAD : AD M) {j e C : M} (hj : IsCoding j)
    (he : IsEnum e (modSet : M)) (hC : C ⊆ (ω : M) ^ (ω : M)) : WLT C (diag j e C) := by
  have hd := not_diag_wle (C := C) hj he
  refine ⟨?_, hd.1⟩
  have hs : diag j e C ⊆ (ω : M) ^ (ω : M) := fun x hx => (mem_diag_iff.1 hx).1
  rcases hAD.wadge hM (((ω : M) ^ (ω : M)) \ C) hs with h | h
  · exact absurd h hd.2
  · rwa [show ((ω : M) ^ (ω : M)) \ (((ω : M) ^ (ω : M)) \ C) = C from by
      ext x; simp only [mem_sdiff_iff]
      exact ⟨fun ⟨hx, h⟩ => by by_contra h'; exact h ⟨hx, h'⟩, fun hx =>
          ⟨hC x hx, fun h => h.2 hx⟩⟩]
      at h

end ADPlus
