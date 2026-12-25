import ADPlus.DefinitionChecks
import ADPlus.MainTheorem
import Foundation.FirstOrder.SetTheory.Universe

/-!
# What the statement says: checks by proof

These theorems restate the definitions used in the main theorem in the words of the textbooks and
prove the equivalence.

* `zf_iff_explicit`: a structure is a model of this project's `ZF` iff it satisfies Extensionality,
  Foundation, Pairing, Union, Power Set, Infinity, Separation and Replacement, written out.
* `determined_iff_textbook`: `Determined X A` is the usual definition of determinacy with one
strategy `π : X^{<ω} → X`.
* `adReal_iff_textbook`: `ADReal` says that every `A ⊆ (ω^ω)^ω` is determined. `adReal_iff_any`:
restricting to sets of plays makes no difference.
* `OrdinalDet.toAD`: the last clause of `AD⁺` includes `AD`, so its hypotheses can be satisfied.
-/

universe u

namespace ADPlus

section explicit

open FirstOrder Language

variable {M : Type u} [setLang.Structure M]

/-- **The axioms of ZF, written out.** -/
theorem zf_iff_explicit : M ⊨ ZF ↔
    (∀ a b : M, (∀ x, x ε a ↔ x ε b) → a = b) ∧
    (∀ a : M, (∃ x, x ε a) → ∃ x, x ε a ∧ ∀ y, y ε a → ¬ y ε x) ∧
    (∀ a b : M, ∃ c, ∀ x, x ε c ↔ x = a ∨ x = b) ∧
    (∀ a : M, ∃ b, ∀ x, x ε b ↔ ∃ y, y ε a ∧ x ε y) ∧
    (∀ a : M, ∃ b, ∀ x, x ε b ↔ ∀ y, y ε x → y ε a) ∧
    (∃ w : M, (∃ e, e ε w ∧ ∀ x, ¬ x ε e) ∧ ∀ n, n ε w → ∃ s, s ε w ∧ ∀ x, x ε s ↔ x ε n ∨ x = n) ∧
    (∀ (n : ℕ) (φ : setLang.Formula (Fin n ⊕ Unit)) (ps : Fin n → M) (a : M),
      ∃ b, ∀ x, x ε b ↔ x ε a ∧ φ.Realize (Sum.elim ps fun _ => x)) ∧
    (∀ (n : ℕ) (φ : setLang.Formula (Fin n ⊕ Bool)) (ps : Fin n → M) (a : M),
      (∀ x, x ε a → ∃ z, ∀ y, φ.Realize (Sum.elim ps fun b => _root_.cond b y x) ↔ y = z) →
      ∃ b, ∀ y, y ε b ↔ ∃ x, x ε a ∧ φ.Realize (Sum.elim ps fun b => _root_.cond b y x)) := by
  rw [Theory.model_iff]
  constructor
  · intro h
    exact ⟨realize_extensionalityAx.1 (h _ .extensionality),
        realize_foundationAx.1 (h _ .foundation),
      realize_pairingAx.1 (h _ .pairing), realize_unionAx.1 (h _ .union),
          realize_powersetAx.1 (h _ .powerset),
      realize_infinityAx.1 (h _ .infinity), fun n φ =>
          (realize_separationAx φ).1 (h _ (.separation φ)),
      fun n φ => (realize_replacementAx φ).1 (h _ (.replacement φ))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ σ (hσ : IsZFAxiom σ)
    cases hσ with
    | extensionality => exact realize_extensionalityAx.2 h1
    | foundation => exact realize_foundationAx.2 h2
    | pairing => exact realize_pairingAx.2 h3
    | union => exact realize_unionAx.2 h4
    | powerset => exact realize_powersetAx.2 h5
    | infinity => exact realize_infinityAx.2 h6
    | separation φ => exact (realize_separationAx φ).2 (h7 _ φ)
    | replacement φ => exact (realize_replacementAx φ).2 (h8 _ φ)

end explicit

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The even numbers are the unique e ⊆ ω with 0 ∈ e, alternating at successors -/
theorem evens_char (hM : M ⊨ ZF) : ∀ e : M, e ⊆ (ω : M) →
    (e = evens ↔ ∅ ∈ e ∧ ∀ k ∈ (ω : M), (succ k ∈ e ↔ k ∉ e)) := by
  have h0 : (∅ : M) ∈ (evens : M) := mem_evens_iff.2 (isEvenNat_zero hM (isEmp_iff.2 rfl))
  have hs : ∀ k ∈ (ω : M), (succ k ∈ (evens : M) ↔ k ∉ (evens : M)) := fun k hk => by
    rw [mem_evens_iff, mem_evens_iff]
    exact isEvenNat_succ hM (isOmega_iff.2 rfl) hk (isSucc_iff.2 rfl)
  intro e he
  constructor
  · rintro rfl; exact ⟨h0, hs⟩
  · rintro ⟨h0', hs'⟩
    have : ∀ n ∈ (ω : M), n ∈ e ↔ n ∈ (evens : M) := by
      apply naturalNumber_induction
      · definability
      · simp only [zero_def]; exact iff_of_true h0' h0
      · intro n hn ih; rw [hs' n hn, hs n hn, ih]
    ext n
    exact ⟨fun h => (this n (he n h)).1 h, fun h =>
        (this n ((mem_evens_iff.1 h) |> fun ⟨w, _, _, hw, h, _⟩ => by
      obtain rfl := isOmega_iff.1 hw; exact h)).2 h⟩

/-- Larson 1.1, literally: a function π : X^{<ω} → X such that every x ∈ X^ω with
x(n) = π(x↾n) at all even n is in A, or the same with odd n and not in A. -/
def TextbookDet (X A : M) : Prop := ∃ π ∈ X ^ finSeq X,
  (∀ x ∈ X ^ (ω : M), (∀ n ∈ (evens : M), x ‘ n = π ‘ (x ↾ n)) → x ∈ A) ∨
  (∀ x ∈ X ^ (ω : M), (∀ n ∈ (ω : M), n ∉ (evens : M) → x ‘ n = π ‘ (x ↾ n)) → x ∉ A)

lemma restr_fin {X x n : M} (hx : x ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) : x ↾ n ∈ finSeq X := by
  refine mem_finSeq_iff.2 ⟨n, hn, isFunc_iff.1 ⟨fun q hq => ?_, fun k hk => ?_⟩⟩
  · obtain ⟨hq, k, y, hk, hy⟩ := isRestr_iff.2 (rfl : x ↾ n = x ↾ n) q |>.1 hq
    obtain ⟨a, b, -, hb, hab⟩ := (isFunc_iff.2 hx).1 q hq
    rw [isOPair_iff] at hy hab
    obtain ⟨rfl, rfl⟩ := kpair_inj (hy.symm.trans hab)
    exact ⟨k, y, hk, hb, isOPair_iff.2 hy⟩
  · have hkw := subset_omega_of_mem n hn k hk
    obtain ⟨y, hy, hu⟩ := (isFunc_iff.2 hx).2 k hkw
    refine ⟨y, ?_, fun z hz => hu z ?_⟩
    · obtain ⟨q, hq, hqx⟩ := hy
      exact ⟨q, hq, isRestr_iff.2 (rfl : x ↾ n = x ↾ n) q |>.2 ⟨hqx, k, y, hk, hq⟩⟩
    · obtain ⟨q, hq, hqx⟩ := hz
      exact ⟨q, hq, (isRestr_iff.2 (rfl : x ↾ n = x ↾ n) q |>.1 hqx).1⟩

lemma follows_val {X σ x n : M} (hσ : σ ∈ X ^ finSeq X) (hx : x ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) :
    FollowsAt σ x n ↔ x ‘ n = σ ‘ (x ↾ n) := by
  rw [followsAt_iff]
  constructor
  · rintro ⟨y, h1, h2⟩; rw [value_eq hσ h1, value_eq hx h2]
  · intro h
    exact ⟨_, kpair_value_mem hσ (restr_fin hx hn), h ▸ kpair_value_mem hx hn⟩

/-- `Determined` is Larson's definition. -/
theorem determined_iff_textbook (X A : M) : Determined X A ↔ TextbookDet X A := by
  have ew : ∀ n ∈ (evens : M), n ∈ (ω : M) := fun n h => (mem_sep_iff.1 h).1
  constructor
  · rintro (⟨σ, h, h'⟩ | ⟨σ, h, h'⟩)
    · rw [isStrategy_iff] at h
      refine ⟨σ, h, .inl fun x hx hf => h' x (isPlay_iff.2 hx) fun w n hw hn he => ?_⟩
      obtain rfl := isOmega_iff.1 hw
      exact (follows_val h hx hn).2 (hf n (mem_evens_iff.2 he))
    · rw [isStrategy_iff] at h
      refine ⟨σ, h, .inr fun x hx hf => h' x (isPlay_iff.2 hx) fun w n hw hn he => ?_⟩
      obtain rfl := isOmega_iff.1 hw
      exact (follows_val h hx hn).2 (hf n hn (mt mem_evens_iff.1 he))
  · rintro ⟨σ, h, h' | h'⟩
    · refine .inl ⟨σ, isStrategy_iff.2 h, fun x hx hf => h' x (isPlay_iff.1 hx) fun n hn => ?_⟩
      exact (follows_val h (isPlay_iff.1 hx) (ew n hn)).1 (hf _ n (isOmega_iff.2 rfl) (ew n hn)
          (mem_evens_iff.1 hn))
    · refine .inr ⟨σ, isStrategy_iff.2 h, fun x hx hf => h' x (isPlay_iff.1 hx) fun n hn he => ?_⟩
      exact (follows_val h (isPlay_iff.1 hx) hn).1 (hf _ n (isOmega_iff.2 rfl)
          hn (mt mem_evens_iff.2 he))

/-- AD_ℝ is: every A ⊆ (ω^ω)^ω is determined. -/
theorem adReal_iff_textbook : ADReal M ↔ ∀ A ⊆ (((ω : M) ^ (ω : M)) ^ (ω : M) : M),
    TextbookDet ((ω : M) ^ (ω : M)) A := by
  constructor
  · intro h A hA
    exact (determined_iff_textbook _ _).1 (h _ (isReals_iff.2 rfl) A fun p hp =>
        isPlay_iff.2 (hA p hp))
  · rintro h R hR A hA
    obtain rfl := isReals_iff.1 hR
    exact (determined_iff_textbook _ _).2 (h A fun p hp => isPlay_iff.1 (hA p hp))

/-- Payoffs that are not sets of plays would not change the axiom. -/
theorem adReal_iff_any : ADReal M ↔ ∀ A : M, TextbookDet ((ω : M) ^ (ω : M)) A := by
  rw [adReal_iff_textbook]
  refine ⟨fun h A => ?_, fun h A _ => h A⟩
  obtain ⟨π, hπ, h⟩ := h {x ∈ (((ω : M) ^ (ω : M)) ^ (ω : M) : M) ; x ∈ A} fun x hx =>
      (mem_sep_iff.1 hx).1
  exact ⟨π, hπ, h.imp (fun h x hx hf => (mem_sep_iff.1 (h x hx hf)).2)
    fun h x hx hf hA => h x hx hf (mem_sep_iff.2 ⟨hx, hA⟩)⟩

/-- The case γ = ω, h = id of <Θ-determinacy is AD. -/
theorem OrdinalDet.toAD (hM : M ⊨ ZF) (h : OrdinalDet M) : ∀ A ⊆ ((ω : M) ^ (ω : M) : M),
    TextbookDet (ω : M) A := by
  intro A hA
  rw [← determined_iff_textbook]
  have hid : ∀ x ∈ ((ω : M) ^ (ω : M) : M), ∀ y, ⟨x, y⟩ₖ ∈ identity ((ω : M) ^ (ω : M) : M) ↔
      y = x := by
    intro x hx y; simp [hx, eq_comm]
  refine h ((ω : M) ^ (ω : M)) ω ((ω : M) ^ (ω : M)) (identity ((ω : M) ^ (ω : M)))
      A A (isReals_iff.2 rfl) ?_ ⟨0, mem_iff_mem.2 zero_mem_ω⟩ ?_
    (fun p => isPlay_iff.symm) (isFunc_iff.2 (by simp)) ?_ hA ?_
  · refine ⟨fun x hx => subset_omega_of_mem x hx, fun x hx =>
      isTrans_of_mem_omega hM (isOmega_iff.2 rfl) x hx⟩
  · -- x ↦ x(0)
    refine ⟨{q ∈ ((ω : M) ^ (ω : M) : M) ×ˢ (ω : M) ; ∃ x, q = ⟨x, x ‘ 0⟩ₖ}, ?_, ?_⟩
    · refine ⟨fun q hq => ?_, fun x hx => ⟨x ‘ 0, ?_, ?_⟩⟩
      · obtain ⟨hq, x, rfl⟩ := mem_sep_iff.1 (mem_iff_mem.1 hq)
        obtain ⟨h1, h2⟩ := kpair_mem_iff.1 hq
        exact ⟨x, x ‘ 0, h1, h2, isOPair_iff.2 rfl⟩
      · exact app_iff.2 (mem_sep_iff.2 ⟨kpair_mem_iff.2 ⟨hx, value_mem hx zero_mem_ω⟩, x, rfl⟩)
      · intro y hy
        obtain ⟨-, x', hx'⟩ := mem_sep_iff.1 (app_iff.1 hy)
        obtain ⟨rfl, rfl⟩ := kpair_inj hx'; rfl
    · intro y hy
      have hc : ((ω : M) ×ˢ {y} : M) ∈ ((ω : M) ^ (ω : M) : M) := isFunc_iff.1 ⟨fun q hq => by
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.1 (mem_iff_mem.1 hq)
        exact ⟨a, b, ha, by rw [mem_singleton_iff.1 hb]; exact hy, isOPair_iff.2 rfl⟩,
        fun a ha => ⟨y, app_iff.2 (kpair_mem_iff.2 ⟨ha, by simp⟩), fun z hz => by
          simpa using (kpair_mem_iff.1 (app_iff.1 hz)).2⟩⟩
      refine ⟨(ω : M) ×ˢ {y}, hc, app_iff.2 (mem_sep_iff.2 ⟨kpair_mem_iff.2 ⟨hc, hy⟩, (ω : M)
          ×ˢ {y}, ?_⟩)⟩
      rw [value_eq (y := y) hc (kpair_mem_iff.2 ⟨zero_mem_ω, by simp⟩)]
  · intro w p n hw hp hn
    obtain rfl := isOmega_iff.1 hw
    refine ⟨succ n, mem_iff_mem.2 (ω_succ_closed (mem_iff_mem.1 hn)), fun q hq hpq x x' m hx hx' =>
        ?_⟩
    rw [app_iff, hid p hp] at hx; rw [app_iff, hid q hq] at hx'
    subst hx hx'
    exact hpq n m (by simp [mem_iff_mem])
  · intro p
    constructor
    · exact fun hp => ⟨hA p hp, p, app_iff.2 ((hid p (hA p hp) p).2 rfl), hp⟩
    · rintro ⟨hp, x, hx, hB⟩
      rw [app_iff, hid p hp] at hx; exact hx ▸ hB
/-- Suslin in the sense of Larson 6.1: a tree of pairs of sequences of equal length, closed under
restriction. -/
def IsTreeOn (κ T : M) : Prop := (∀ q ∈ T, ∃ n ∈ (ω : M), ∃ s ∈ (ω : M) ^ n, ∃ t ∈ κ ^ n,
    q = ⟨s, t⟩ₖ) ∧
  ∀ s t, ⟨s, t⟩ₖ ∈ T → ∀ k ∈ domain s, ⟨s ↾ k, t ↾ k⟩ₖ ∈ T
theorem isSuslinAt_iff (A κ : M) (hA : A ⊆ ((ω : M) ^ (ω : M) : M))
    : IsSuslinAt ((ω : M) ^ (ω : M)) A κ ↔
    ∃ T : M, ∀ x ∈ ((ω : M) ^ (ω : M) : M), x ∈ A ↔ ∃ f ∈ κ ^ (ω : M), ∀ n ∈ (ω : M),
        ⟨x ↾ n, f ↾ n⟩ₖ ∈ T := by
  constructor
  · rintro ⟨w, T, hw, h⟩
    obtain rfl := isOmega_iff.1 hw
    refine ⟨T, fun x hx => ((h x).trans (and_iff_right hx)).trans ?_⟩
    simp only [isFunc_iff, isRestr_iff, isOPair_iff, mem_iff_mem]
    simp
  · rintro ⟨T, h⟩
    refine ⟨ω, T, isOmega_iff.2 rfl, fun x => ?_⟩
    simp only [isFunc_iff, isRestr_iff, isOPair_iff, mem_iff_mem]
    constructor
    · intro hx; refine ⟨hA x hx, ?_⟩; simpa using (h x (hA x hx)).1 hx
    · rintro ⟨hx, hf⟩; exact (h x hx).2 (by simpa using hf)

end ADPlus

/-!
## Further tests of the definitions

Nothing else in the project uses these theorems.

* `zf_has_model`: this project's `ZF` has a model, so the main theorem is not about nothing.
* `exists_omega_and_reals`, `nonempty_of_zf`, `reals_nonempty`: every model of `ZF` has an `ω` and a
  nonempty set of reals.
* `winI_of_all`, `winII_of_none`, `not_winII_of_all`, `not_winI_of_none`: a game whose
  payoff contains every play is won by I and not by II; one with empty payoff is won by II and not
  by I.
* `not_determined_empty`: no game on the empty set is determined. For this reason `OrdinalDet`
  speaks about nonzero ordinals only.
* `OrdinalDet.ad`, `ADPlusAxiom.ad`: `AD⁺`, as defined here, includes this project's `AD`.
* `ordinalDet_iff_textbook`: `OrdinalDet` is `<Θ`-determinacy as in the textbooks.
* `isSuslinAt_iff_tree`, `IsSuslin.exists_tree`: allowing any set `T` in the definition of Suslin
  sets, instead of a tree, makes no difference.
* `not_isInfCard_succ_omega`: `ω + 1` is not an infinite cardinal in the sense of `IsInfCard`.
* `isInfBorel_univ`, `isInfBorel_compl`, `isInfBorel_union`, `isInfBorel_inter`: the ∞-Borel sets
  form an algebra.
-/

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

section models

/-- This project's `ZF` has a model: Foundation's `Universe`, which is constructed in Lean. That
model also satisfies the axiom of choice, but it is used only here, not in the main theorem. -/
theorem zf_has_model : ∃ (M : Type 1) (_ : setLang.Structure M), M ⊨ ZF := by
  have hM : Universe.{0}↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstance
  let _ := ToFoundation.ofSetStructure Universe.{0}
  exact ⟨Universe.{0}, inferInstance, @ToFoundation.models_ZF_of_foundation Universe.{0} _ _ hM⟩

variable {M : Type u} [setLang.Structure M]

/-- Every model of `ZF` has an `ω` and a set of all reals. -/
theorem exists_omega_and_reals (hM : M ⊨ ZF) : ∃ w R : M, IsOmega w ∧ IsReals R :=
  let ⟨w, hw⟩ := exists_omega hM
  let ⟨R, hR⟩ := exists_reals hM
  ⟨w, R, hw, hR⟩

/-- Models of `ZF` are nonempty, so the assumption `[Nonempty M]` in `MainStatement` costs
nothing. -/
theorem nonempty_of_zf (hM : M ⊨ ZF) : Nonempty M :=
  let ⟨w, _⟩ := exists_omega hM
  ⟨w⟩

/-- There is a real. -/
theorem reals_nonempty (hM : M ⊨ ZF) {R : M} (hR : IsReals R) : ∃ x, x ε R := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isReals_iff.1 hR
  exact ⟨identity ω, mem_iff_mem.2 (identity_mem_function ω)⟩

end models

section games

variable {M : Type u} [setLang.Structure M]

lemma exists_strategy (hM : M ⊨ ZF) {X a : M} (ha : a ε X) : ∃ σ, IsStrategy σ X := by
  have : Nonempty M := ⟨X⟩
  have := ToFoundation.models_ZF hM
  obtain ⟨σ, hσ, -⟩ := exists_graph (X := finSeq X) (Y := X) (fun _ => a) (by definability)
    fun _ _ => mem_iff_mem.1 ha
  exact ⟨σ, isStrategy_iff.2 hσ⟩

/-- If the payoff contains every play, then I wins. -/
theorem winI_of_all (hM : M ⊨ ZF) {X A a : M} (ha : a ε X)
    (hA : ∀ p, IsPlay p X → p ε A) :
    ∃ σ, IsStrategy σ X ∧ ∀ p, IsPlay p X → FollowsI σ p → p ε A :=
  let ⟨σ, hσ⟩ := exists_strategy hM ha
  ⟨σ, hσ, fun p hp _ => hA p hp⟩

/-- If the payoff is empty, then II wins. -/
theorem winII_of_none (hM : M ⊨ ZF) {X A a : M} (ha : a ε X) (hA : ∀ p, ¬ p ε A) :
    ∃ τ, IsStrategy τ X ∧ ∀ p, IsPlay p X → FollowsII τ p → ¬ p ε A :=
  let ⟨τ, hτ⟩ := exists_strategy hM ha
  ⟨τ, hτ, fun p _ _ => hA p⟩

/-- If the payoff contains every play, then II has no winning strategy. -/
theorem not_winII_of_all (hM : M ⊨ ZF) {X A a : M} (ha : a ε X)
    (hA : ∀ p, IsPlay p X → p ε A) :
    ¬ ∃ τ, IsStrategy τ X ∧ ∀ p, IsPlay p X → FollowsII τ p → ¬ p ε A := by
  rintro ⟨τ, hτ, h⟩
  obtain ⟨σ, hσ, h'⟩ := winI_of_all hM ha hA
  exact not_both_win hM hσ hτ h' h

/-- If the payoff is empty, then I has no winning strategy. -/
theorem not_winI_of_none (hM : M ⊨ ZF) {X A a : M} (ha : a ε X) (hA : ∀ p, ¬ p ε A) :
    ¬ ∃ σ, IsStrategy σ X ∧ ∀ p, IsPlay p X → FollowsI σ p → p ε A := by
  rintro ⟨σ, hσ, h⟩
  obtain ⟨τ, hτ, h'⟩ := winII_of_none hM ha hA
  exact not_both_win hM hσ hτ h h'

/-- No game on the empty set is determined, because there is no strategy at all. -/
theorem not_determined_empty (hM : M ⊨ ZF) {X A : M} (hX : IsEmp X) : ¬ Determined X A := by
  have : Nonempty M := ⟨X⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isEmp_iff.1 hX
  have key : ∀ σ : M, ¬ IsStrategy σ (∅ : M) := fun σ hσ =>
    not_mem_empty (value_mem (isStrategy_iff.1 hσ) (empty_mem_finSeq _))
  rintro (⟨σ, hσ, -⟩ | ⟨σ, hσ, -⟩) <;> exact key σ hσ

/-- `<Θ`-determinacy includes `AD`. -/
theorem OrdinalDet.ad (hM : M ⊨ ZF) (h : OrdinalDet M) : AD M := by
  intro w hw A hA
  have : Nonempty M := ⟨w⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isOmega_iff.1 hw
  exact (determined_iff_textbook _ _).2 (h.toAD hM A fun p hp => isPlay_iff.1 (hA p hp))

/-- `AD⁺` includes `AD`. -/
theorem ADPlusAxiom.ad (hM : M ⊨ ZF) (h : ADPlusAxiom M) : AD M := h.2.2.ad hM

end games

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section ordinalGames

/-- `<Θ`-determinacy in the words of Larson's Chapter 7, for nonzero `γ`: if `γ` is a surjective
image of the reals, `h : γ^ω → ω^ω` is continuous and `B ⊆ ω^ω`, then the game on `γ` with payoff
`h⁻¹[B]` is determined. -/
def TextbookOrdinalDet (M : Type u) [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ γ : M, IsOrdinal γ → γ ≠ ∅ →
    (∃ g ∈ γ ^ ((ω : M) ^ (ω : M)), ∀ y ∈ γ, ∃ x ∈ (ω : M) ^ (ω : M), g ‘ x = y) →
    ∀ h ∈ ((ω : M) ^ (ω : M)) ^ (γ ^ (ω : M)),
      (∀ p ∈ γ ^ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ γ ^ (ω : M), q ↾ k = p ↾ k →
        (h ‘ q) ‘ n = (h ‘ p) ‘ n) →
      ∀ B ⊆ ((ω : M) ^ (ω : M) : M), ∀ A : M, (∀ p, p ∈ A ↔ p ∈ γ ^ (ω : M) ∧ h ‘ p ∈ B) →
        TextbookDet γ A

/-- Continuity, stated with restrictions, gives `IsCont`. -/
lemma isCont_of_restrict {γ h : M} (hh : h ∈ ((ω : M) ^ (ω : M)) ^ (γ ^ (ω : M)))
    (hc : ∀ p ∈ γ ^ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ γ ^ (ω : M), q ↾ k = p ↾ k →
        (h ‘ q) ‘ n = (h ‘ p) ‘ n) : IsCont h (γ ^ (ω : M)) := by
  intro w p n hw hp hn
  obtain rfl := isOmega_iff.1 hw
  obtain ⟨k, hk, hkq⟩ := hc p hp n hn
  refine ⟨k, hk, fun q hq hqp x x' m hx hx' => ?_⟩
  obtain rfl := value_eq hh (app_iff.1 hx)
  obtain rfl := value_eq hh (app_iff.1 hx')
  have hqk : q ↾ k = p ↾ k := by
    refine function_ext (restrict_mem_function hq hk) (restrict_mem_function hp hk)
      fun i hi y _ hy => ?_
    obtain ⟨hy, -⟩ := kpair_mem_restrict_iff.1 hy
    exact kpair_mem_restrict_iff.2 ⟨app_iff.1 ((hqp i y hi).2 (app_iff.2 hy)), hi⟩
  have hfn := hkq q hq hqk
  have hvp := value_mem hh hp
  have hvq := value_mem hh hq
  rw [app_iff, app_iff]
  constructor
  · intro h'; rw [← value_eq hvp h', ← hfn]; exact kpair_value_mem hvq hn
  · intro h'; rw [← value_eq hvq h', hfn]; exact kpair_value_mem hvp hn

/-- `OrdinalDet` is `<Θ`-determinacy as in the textbooks. -/
theorem ordinalDet_iff_textbook : OrdinalDet M ↔ TextbookOrdinalDet M := by
  constructor
  · intro H γ hγ hne ⟨g, hg, hgs⟩ h hh hc B hB A hA
    obtain ⟨a, ha⟩ : ∃ a, a ∈ γ := by
      by_contra hcon
      exact hne (isEmp_iff.1 fun x hx => hcon ⟨x, hx⟩)
    refine (determined_iff_textbook γ A).1 (H ((ω : M) ^ (ω : M)) γ (γ ^ (ω : M)) h B A
      (isReals_iff.2 rfl) (isOrd_iff.2 hγ) ⟨a, ha⟩ ⟨g, isSurj_iff.2 ⟨hg, hgs⟩⟩
      (fun p => isPlay_iff.symm) (isFunc_iff.2 hh) (isCont_of_restrict hh hc) hB fun p => ?_)
    rw [mem_iff_mem, hA]
    refine and_congr_right fun hp => ?_
    constructor
    · intro hpB; exact ⟨_, app_iff.2 (kpair_value_mem hh hp), hpB⟩
    · rintro ⟨x, hx, hxB⟩; rw [value_eq hh (app_iff.1 hx)]; exact hxB
  · intro H R γ S h B A hR hγ ⟨a, ha⟩ ⟨g, hg⟩ hS hh hc hB hA
    obtain rfl := isReals_iff.1 hR
    obtain rfl : S = γ ^ (ω : M) := by
      ext p; exact (hS p).trans isPlay_iff
    have hh' := isFunc_iff.1 hh
    obtain ⟨hg', hgs⟩ := isSurj_iff.1 hg
    refine (determined_iff_textbook γ A).2 (H γ (isOrd_iff.1 hγ)
      (fun he => by rw [he] at ha; exact not_mem_empty (mem_iff_mem.1 ha))
      ⟨g, hg', hgs⟩ h hh' (contOn_of_isCont hh' hc).2 B hB A fun p => ?_)
    rw [← mem_iff_mem, hA]
    refine and_congr_right fun hp => ?_
    constructor
    · rintro ⟨x, hx, hxB⟩; rw [value_eq hh' (app_iff.1 hx)]; exact hxB
    · intro hpB; exact ⟨_, app_iff.2 (kpair_value_mem hh' hp), hpB⟩

end ordinalGames

section suslin

/-- `IsSuslinAt` allows any set `T`. This is equivalent to the textbook definition, where `T` is a
tree on `ω × κ`. No choice is used: the tree consists of the pairs in `T` whose restrictions are all
in `T`. -/
theorem isSuslinAt_iff_tree {A κ : M} :
    IsSuslinAt ((ω : M) ^ (ω : M)) A κ ↔ ∃ T : M, IsTreeOn κ T ∧
      ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧
        ∃ f ∈ κ ^ (ω : M), ∀ n ∈ (ω : M), ⟨x ↾ n, f ↾ n⟩ₖ ∈ T := by
  have base : IsSuslinAt ((ω : M) ^ (ω : M)) A κ ↔ ∃ T : M, ∀ x, x ∈ A ↔
      x ∈ (ω : M) ^ (ω : M) ∧ ∃ f ∈ κ ^ (ω : M), ∀ n ∈ (ω : M), ⟨x ↾ n, f ↾ n⟩ₖ ∈ T := by
    constructor
    · rintro ⟨w, T, hw, h⟩
      obtain rfl := isOmega_iff.1 hw
      refine ⟨T, fun x => ?_⟩
      have := h x
      simp only [mem_iff_mem, isFunc_iff, isRestr_iff, isOPair_iff] at this
      rw [this]
      refine and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ =>
        forall₂_congr fun n _ => ?_
      constructor
      · rintro ⟨s, t, q, rfl, rfl, rfl, hq⟩; exact hq
      · intro hq; exact ⟨_, _, _, rfl, rfl, rfl, hq⟩
    · rintro ⟨T, h⟩
      refine ⟨ω, T, isOmega_iff.2 rfl, fun x => ?_⟩
      simp only [mem_iff_mem, isFunc_iff, isRestr_iff, isOPair_iff]
      rw [h x]
      refine and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ =>
        forall₂_congr fun n _ => ?_
      constructor
      · intro hq; exact ⟨_, _, _, rfl, rfl, rfl, hq⟩
      · rintro ⟨s, t, q, rfl, rfl, rfl, hq⟩; exact hq
  rw [base]
  constructor
  · rintro ⟨T₀, h⟩
    obtain ⟨T, hT⟩ := separation_exists T₀ (fun q => ∃ n ∈ (ω : M), ∃ s ∈ (ω : M) ^ n,
      ∃ t ∈ κ ^ n, q = ⟨s, t⟩ₖ ∧ ∀ k ∈ n, ⟨s ↾ k, t ↾ k⟩ₖ ∈ T₀) (by definability)
    have hsub : ∀ n ∈ (ω : M), ∀ k ∈ n, k ⊆ n ∧ k ∈ (ω : M) := fun n hn k hk =>
      ⟨(IsOrdinal.nat hn).transitive _ hk, subset_omega_of_mem n hn k hk⟩
    refine ⟨T, ⟨fun q hq => ?_, fun s t hst k hk => ?_⟩, fun x => (h x).trans
      (and_congr_right fun hx => exists_congr fun f => and_congr_right fun hf =>
        ⟨fun hall n hn => ?_, fun hall n hn => ((hT _).1 (hall n hn)).1⟩)⟩
    · obtain ⟨-, n, hn, s, hs, t, ht, rfl, -⟩ := (hT q).1 hq
      exact ⟨n, hn, s, hs, t, ht, rfl⟩
    · obtain ⟨-, n, hn, s', hs', t', ht', he, hall⟩ := (hT _).1 hst
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
      rw [domain_eq_of_mem_function hs'] at hk
      obtain ⟨hkn, hkω⟩ := hsub n hn k hk
      refine (hT _).2 ⟨hall k hk, k, hkω, _, restrict_mem_function' hs' hkn, _,
        restrict_mem_function' ht' hkn, rfl, fun k' hk' => ?_⟩
      have hk'k : k' ⊆ k := (hsub k hkω k' hk').1
      rw [restrict_restrict_of_subset hk'k, restrict_restrict_of_subset hk'k]
      exact hall k' (hkn k' hk')
    · refine (hT _).2 ⟨hall n hn, n, hn, _, restrict_mem_function hx hn, _,
        restrict_mem_function hf hn, rfl, fun k hk => ?_⟩
      obtain ⟨hkn, hkω⟩ := hsub n hn k hk
      rw [restrict_restrict_of_subset hkn, restrict_restrict_of_subset hkn]
      exact hall k hkω
  · rintro ⟨T, -, h⟩
    exact ⟨T, h⟩

/-- A Suslin set, in the sense of `IsSuslin`, is the projection of a tree on `ω × γ` for some
ordinal `γ`. This is Larson's definition. -/
theorem IsSuslin.exists_tree {A : M} (h : IsSuslin ((ω : M) ^ (ω : M)) A) :
    ∃ γ : M, IsOrdinal γ ∧ ∃ T : M, IsTreeOn γ T ∧ ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧
      ∃ f ∈ γ ^ (ω : M), ∀ n ∈ (ω : M), ⟨x ↾ n, f ↾ n⟩ₖ ∈ T :=
  let ⟨κ, hκ, hs⟩ := h
  ⟨κ, isOrd_iff.1 hκ.1, isSuslinAt_iff_tree.1 hs⟩

/-- `ω + 1` is an ordinal above `ω`, but not an infinite cardinal: `ω` maps onto it. -/
theorem not_isInfCard_succ_omega : ¬ IsInfCard (succ (ω : M)) := by
  classical
  rintro ⟨-, -, h⟩
  refine h ω (mem_iff_mem.2 (mem_succ_self _)) ?_
  let r : M → M := fun n => if n = ∅ then ω else ⋃ˢ n
  have hr : ℒₛₑₜ-function₁ r := by
    change ℒₛₑₜ-relation (fun y n : M => y = r n)
    simp only [r, eq_ite_iff]
    definability
  have hmem : ∀ n ∈ (ω : M), r n ∈ succ (ω : M) := fun n hn => by
    by_cases h0 : n = ∅
    · simp [r, h0]
    · simp only [r, ite_eq_right h0]
      rcases zero_or_succ n hn with rfl | ⟨m, hm, rfl⟩
      · exact absurd zero_def h0
      · rw [sUnion_succ (IsOrdinal.nat hm)]
        exact mem_succ_iff.2 (.inr hm)
  obtain ⟨g, hg, hgr⟩ := exists_graph (X := (ω : M)) (Y := succ (ω : M)) r hr hmem
  have h0 : (∅ : M) ∈ (ω : M) := by simp
  refine ⟨g, isSurj_iff.2 ⟨hg, fun y hy => ?_⟩⟩
  rcases mem_succ_iff.1 hy with rfl | hy
  · exact ⟨∅, h0, value_eq hg ((hgr _ _).2 ⟨h0, by simp [r]⟩)⟩
  · refine ⟨succ y, ω_succ_closed hy, value_eq hg ((hgr _ _).2 ⟨ω_succ_closed hy, ?_⟩)⟩
    have hne : succ y ≠ ∅ := fun h => not_mem_empty (h ▸ mem_succ_self y)
    simp only [r, ite_eq_right hne]
    exact (sUnion_succ (IsOrdinal.nat hy)).symm

end suslin

section infBorel

/-- A set with a code that is definable from `p` is in the algebra `IB p`. -/
lemma mem_IB_of_code (hM : M ⊨ ZF) {p c A : M} (hcp : c ∈ OD p) (hc : IsBorelCode c)
    (hA : ∀ x, x ε A ↔ x ε ((ω : M) ^ (ω : M) : M) ∧ CodeTrue c x) :
    A ∈ IB p ((ω : M) ^ (ω : M)) :=
  IB.of_code hM hcp hc fun x => by simpa [mem_iff_mem] using hA x

/-- The set of all reals is ∞-Borel. -/
theorem isInfBorel_univ (hM : M ⊨ ZF) : IsInfBorel ((ω : M) ^ (ω : M)) ((ω : M) ^ (ω : M)) :=
  IB.isInfBorel hM (IB.whole (reals_mem_OD (∅ : M)))

/-- The complement of an ∞-Borel set is ∞-Borel. -/
theorem isInfBorel_compl (hM : M ⊨ ZF) {A : M} (hA : IsInfBorel ((ω : M) ^ (ω : M)) A) :
    IsInfBorel ((ω : M) ^ (ω : M)) (((ω : M) ^ (ω : M)) \ A) := by
  obtain ⟨c, hc, hAc⟩ := hA
  exact IB.isInfBorel hM (IB.compl (reals_mem_OD c) (mem_IB_of_code hM (self_mem_OD c) hc hAc))

/-- The union of two ∞-Borel sets is ∞-Borel. -/
theorem isInfBorel_union (hM : M ⊨ ZF) {A B : M} (hA : IsInfBorel ((ω : M) ^ (ω : M)) A)
    (hB : IsInfBorel ((ω : M) ^ (ω : M)) B) : IsInfBorel ((ω : M) ^ (ω : M)) (A ∪ B) := by
  obtain ⟨c, hc, hAc⟩ := hA
  obtain ⟨d, hd, hBd⟩ := hB
  obtain ⟨hc', hd'⟩ := of_kpair_OD (self_mem_OD (⟨c, d⟩ₖ : M))
  exact IB.isInfBorel hM (IB.union (reals_mem_OD _) (mem_IB_of_code hM hc' hc hAc)
    (mem_IB_of_code hM hd' hd hBd))

/-- The intersection of two ∞-Borel sets is ∞-Borel. -/
theorem isInfBorel_inter (hM : M ⊨ ZF) {A B : M} (hA : IsInfBorel ((ω : M) ^ (ω : M)) A)
    (hB : IsInfBorel ((ω : M) ^ (ω : M)) B) : IsInfBorel ((ω : M) ^ (ω : M)) (A ∩ B) := by
  obtain ⟨c, hc, hAc⟩ := hA
  obtain ⟨d, hd, hBd⟩ := hB
  obtain ⟨hc', hd'⟩ := of_kpair_OD (self_mem_OD (⟨c, d⟩ₖ : M))
  exact IB.isInfBorel hM (IB.inter (reals_mem_OD _) (mem_IB_of_code hM hc' hc hAc)
    (mem_IB_of_code hM hd' hd hBd))

end infBorel

end ADPlus
