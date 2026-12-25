import ADPlus.StrategyIntegration

/-!
# Ordinal games

`ADReal.ordinalDet`: under `AD_ℝ`, if every set of reals is Suslin, then `<Θ`-determinacy holds.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The shift -/

/-- `σ` is the successor function on `ω`; `compose σ x` is the play `x` without its first move. -/
def IsSuccFun (σ : M) : Prop := σ ∈ (ω : M) ^ (ω : M) ∧ ∀ n ∈ (ω : M), σ ‘ n = succ n

lemma exists_isSuccFun : ∃ σ : M, IsSuccFun σ := by
  obtain ⟨σ, hσ, h⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun n => succ n)
    (by definability) fun n hn => ω_succ_closed hn
  exact ⟨σ, hσ, fun n hn => value_eq hσ ((h _ _).2 ⟨hn, rfl⟩)⟩

lemma IsSuccFun.shift_mem {σ Y x : M} (hσ : IsSuccFun σ) (hx : x ∈ Y ^ (ω : M)) :
    compose σ x ∈ Y ^ (ω : M) := compose_function hσ.1 hx

lemma IsSuccFun.shift_value {σ Y x n : M} (hσ : IsSuccFun σ) (hx : x ∈ Y ^ (ω : M))
    (hn : n ∈ (ω : M)) : (compose σ x) ‘ n = x ‘ (succ n) := by
  rw [value_compose hσ.1 hx hn, hσ.2 n hn]

lemma succ_sub_succ {n k : M} (hn : n ∈ (ω : M)) (hk : k ∈ n) : succ k ∈ succ n := by
  have := IsOrdinal.nat hn
  have := IsOrdinal.of_mem hk
  rcases IsOrdinal.mem_trichotomy (α := succ k) (β := succ n) with h | h | h
  · exact h
  · exact absurd (succ_inj.1 h ▸ hk) (mem_irrefl _)
  · rcases mem_succ_iff.1 h with rfl | h
    · exact absurd (IsOrdinal.toIsTransitive.transitive _ hk _ (mem_succ_self n)) (mem_irrefl _)
    · exact absurd (IsOrdinal.toIsTransitive.transitive _
        (IsOrdinal.toIsTransitive.transitive _ hk _ h) _ (mem_succ_self n)) (mem_irrefl _)

/-- Player II cannot have winning strategies both in the game with payoff `A` and in the shifted
game with the complementary payoff `A'`: play them against each other. -/
lemma not_both (hM : M ⊨ ZF) {Y A A' σ τ τ' : M} (hne : ∃ y, y ∈ Y) (hσ : IsSuccFun σ)
    (hτ : τ ∈ Y ^ finSeq Y) (hτ' : τ' ∈ Y ^ finSeq Y)
    (hA : ∀ x ∈ Y ^ (ω : M), compose σ x ∉ A → x ∈ A')
    (h : ∀ a ∈ Y ^ (ω : M), ∀ x ∈ Y ^ (ω : M), x ↾ (0 : M) = ∅ →
      (∀ i ∈ (ω : M), i ∉ (0 : M) → i ∈ (evens : M) → a ‘ i = x ‘ i) →
        (∀ i ∈ (ω : M), i ∉ (0 : M) → i ∈ (odds : M) → x ‘ i = τ ‘ (a ↾ (succ i))) → x ∉ A)
    (h' : ∀ a ∈ Y ^ (ω : M), ∀ x ∈ Y ^ (ω : M), x ↾ (0 : M) = ∅ →
      (∀ i ∈ (ω : M), i ∉ (0 : M) → i ∈ (evens : M) → a ‘ i = x ‘ i) →
        (∀ i ∈ (ω : M), i ∉ (0 : M) → i ∈ (odds : M) → x ‘ i = τ' ‘ (a ↾ (succ i))) → x ∉ A') :
    False := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨z, hz, -⟩ := exists_graph (X := (ω : M)) (Y := Y) (fun _ => y₀) (by definability)
    fun _ _ => hy₀
  obtain ⟨X, hX, hXv⟩ := exists_plays (Y := Y) ⟨y₀, hy₀⟩ (fun _ m X =>
      if m ∈ (odds : M) then τ' ‘ ((mix z (X ‘ 0)) ↾ (succ m)) else if m = 0 then y₀ else
        τ ‘ ((mix z (compose σ (X ‘ 0))) ↾ m))
    (by
      have h₀ := mix_kdefinable (M := M)
      have h₁ := kelem_univ z; have h₂ := kelem_univ τ; have h₃ := kelem_univ τ'
      have h₄ := kelem_univ y₀; have h₅ := kelem_univ σ; have h₆ := kelem_univ (odds : M)
      refine KDef.definable (K := Set.univ) (k := 4) ?_
      simp only [eq_ite_iff]
      clear * - h₀ h₁ h₂ h₃ h₄ h₅ h₆; kdefinability)
    (fun k _ m hm X hX => by
      have h₀ := value_mem hX zero_mem_ω
      split_ifs
      · exact value_mem hτ' (restrict_mem_finSeq (mix_mem hz h₀) (ω_succ_closed hm))
      · exact hy₀
      · exact value_mem hτ (restrict_mem_finSeq (mix_mem hz (hσ.shift_mem h₀)) hm))
    (fun k _ m hm X hX X' hX' hag => by
      have h₀ := value_mem hX zero_mem_ω
      have h₀' := value_mem hX' zero_mem_ω
      have hlt : ∀ i ∈ m, (X ‘ 0) ‘ i = (X' ‘ 0) ‘ i := fun i hi =>
        hag _ zero_mem_ω i (subset_omega_of_mem m hm i hi) (.inl hi)
      split_ifs with c₁ c₂
      · congr 1
        refine mix_restrict_eq hz h₀ hz h₀' (ω_succ_closed hm) (fun _ _ _ => rfl) fun i hi he => ?_
        rcases mem_succ_iff.1 hi with rfl | hi
        exacts [absurd he (not_evens_of_odds c₁), hlt i hi]
      · rfl
      · congr 1
        refine mix_restrict_eq hz (hσ.shift_mem h₀) hz (hσ.shift_mem h₀') hm (fun _ _ _ => rfl)
          fun i hi he => ?_
        have hiω := subset_omega_of_mem m hm i hi
        rw [hσ.shift_value h₀ hiω, hσ.shift_value h₀' hiω]
        rcases mem_succ_iff.1 (succ_sub_succ hm hi) with h | h
        · exact absurd (h ▸ (succ_mem_odds_iff hM hiω).2 he) c₁
        · exact hlt _ h)
  have hx' := value_mem hX zero_mem_ω
  have hv := hXv 0 zero_mem_ω
  clear hXv
  generalize X ‘ 0 = x' at hx' hv
  have hx := hσ.shift_mem hx'
  have hr : ∀ x : M, x ↾ (0 : M) = ∅ := fun x => by rw [zero_def, restrict_empty_eq]
  have h₁ : x' ∉ A' := h' _ (mix_mem hz hx') _ hx' (hr _) (fun i hi _ he => mix_even hz hx' hi he)
    fun i hi _ ho => by rw [hv i hi]; simp [ho]
  have h₂ : compose σ x' ∉ A := h _ (mix_mem hz hx) _ hx (hr _)
    (fun i hi _ he => mix_even hz hx hi he) fun i hi _ ho => by
      have ho' : succ i ∉ (odds : M) := fun h =>
        not_evens_of_odds ho ((succ_mem_odds_iff hM hi).1 h)
      rw [hσ.shift_value hx' hi, hv _ (ω_succ_closed hi)]
      simp [ho', succ_ne_zero]
  exact h₁ (hA _ hx' h₂)

/-! ### A strategy for player II from one for player I in the shifted game -/

/-- The sequence `z, p(0), p(1), …`. -/
noncomputable def consSeq (P z p : M) : M := insert ⟨0, z⟩ₖ (compose P p)

/-- `P` is the predecessor relation on `ω`. -/
def IsPredRel (P : M) : Prop := ∀ m k, ⟨m, k⟩ₖ ∈ P ↔ k ∈ (ω : M) ∧ m = succ k

lemma exists_isPredRel : ∃ P : M, IsPredRel P := by
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ×ˢ (ω : M)) (fun p => kpair.π₁ p = succ (kpair.π₂ p))
    (by definability)
  refine ⟨P, fun m k => ?_⟩
  rw [hP, kpair_mem_iff]
  simp only [kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2 ▸ ω_succ_closed h.1, h.1⟩, h.2⟩⟩

lemma kpair_mem_consSeq {P z p i y : M} (hP : IsPredRel P) : ⟨i, y⟩ₖ ∈ consSeq P z p ↔
    (i = 0 ∧ y = z) ∨ ∃ k ∈ (ω : M), i = succ k ∧ ⟨k, y⟩ₖ ∈ p := by
  rw [consSeq, mem_insert, kpair_iff, kpair_mem_compose_iff]
  simp only [hP i _]
  exact or_congr_right ⟨fun ⟨k, h₁, h₂⟩ => ⟨k, h₁.1, h₁.2, h₂⟩, fun ⟨k, h₁, h₂, h₃⟩ =>
    ⟨k, ⟨h₁, h₂⟩, h₃⟩⟩

/-- `consSeq P z p` is a function on `D'` if `p` is a function on `D` and
`D' = {0} ∪ {k + 1 : k ∈ D}`. -/
lemma consSeq_mem {P Y D D' z p : M} (hP : IsPredRel P) (hD : D ⊆ (ω : M))
    (hD' : ∀ i, i ∈ D' ↔ i = 0 ∨ ∃ k ∈ D, i = succ k) (hz : z ∈ Y) (hp : p ∈ Y ^ D) :
    consSeq P z p ∈ Y ^ D' := by
  refine mem_function.intro (fun q hq => ?_) fun i hi => ?_
  · rcases mem_insert.1 hq with rfl | h
    · exact kpair_mem_iff.2 ⟨(hD' _).2 (.inl rfl), hz⟩
    · obtain ⟨i, k, y, h₁, h₂, rfl⟩ := mem_compose_iff.1 h
      obtain ⟨-, rfl⟩ := (hP _ _).1 h₁
      obtain ⟨hk, hy⟩ := mem_of_mem_functions hp h₂
      exact kpair_mem_iff.2 ⟨(hD' _).2 (.inr ⟨k, hk, rfl⟩), hy⟩
  · rcases (hD' i).1 hi with rfl | ⟨k, hk, rfl⟩
    · refine ⟨z, (kpair_mem_consSeq hP).2 (.inl ⟨rfl, rfl⟩), fun y hy => ?_⟩
      rcases (kpair_mem_consSeq hP).1 hy with h | ⟨k, -, h, -⟩
      exacts [h.2, absurd h.symm (succ_ne_zero k)]
    · refine ⟨p ‘ k, (kpair_mem_consSeq hP).2 (.inr ⟨k, hD k hk, rfl, kpair_value_mem hp hk⟩),
        fun y hy => ?_⟩
      rcases (kpair_mem_consSeq hP).1 hy with h | ⟨l, -, h, h'⟩
      · exact absurd h.1 (succ_ne_zero k)
      · rw [succ_inj.1 h]; exact (value_eq hp h').symm

lemma mem_succ_iff_pred {n : M} (hn : n ∈ (ω : M)) (i : M) :
    i ∈ succ n ↔ i = 0 ∨ ∃ k ∈ n, i = succ k := by
  constructor
  · intro hi
    have hiω := subset_omega_of_mem _ (ω_succ_closed hn) i hi
    refine (zero_or_succ i hiω).imp id fun ⟨k, hk, h⟩ => ⟨k, ?_, h⟩
    subst h
    have := IsOrdinal.nat hn; have := IsOrdinal.nat hk
    rcases IsOrdinal.mem_trichotomy (α := k) (β := n) with h | rfl | h
    · exact h
    · exact absurd hi (mem_irrefl _)
    · exact absurd ((IsOrdinal.nat (ω_succ_closed hk)).transitive _ (succ_sub_succ hk h) _ hi)
        (mem_irrefl _)
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · rcases sub_of_not_mem (ω_succ_closed hn) zero_mem_ω with h
      by_contra hcon
      exact absurd (h hcon n (mem_succ_self n)) not_mem_empty
    · exact succ_sub_succ hn hk

lemma mem_ω_iff_pred (i : M) : i ∈ (ω : M) ↔ i = 0 ∨ ∃ k ∈ (ω : M), i = succ k :=
  ⟨zero_or_succ i, fun h => by
    rcases h with rfl | ⟨k, hk, rfl⟩; exacts [zero_mem_ω, ω_succ_closed hk]⟩

/-- A winning strategy of player I in the shifted game gives one of player II. -/
lemma exists_strategy_II (hM : M ⊨ ZF) {Y A A' σ S' : M} (hσ : IsSuccFun σ)
    (hA' : ∀ x ∈ A', compose σ x ∉ A) (hS' : S' ∈ Y ^ finSeq Y)
    (h : ∀ x ∈ Y ^ (ω : M), (∀ m ∈ (ω : M), m ∈ (evens : M) → x ‘ m = S' ‘ (x ↾ m)) → x ∈ A') :
    ∃ S ∈ Y ^ finSeq Y, ∀ x ∈ Y ^ (ω : M),
      (∀ m ∈ (ω : M), m ∈ (odds : M) → x ‘ m = S ‘ (x ↾ m)) → x ∉ A := by
  obtain ⟨P, hP⟩ := exists_isPredRel (M := M)
  have hz : S' ‘ ∅ ∈ Y := value_mem hS' (empty_mem_finSeq _)
  generalize hz₀ : S' ‘ ∅ = z at hz
  have hcf : ∀ n ∈ (ω : M), ∀ p ∈ Y ^ n, consSeq P z p ∈ Y ^ (succ n) := fun n hn p hp =>
    consSeq_mem hP (subset_omega_of_mem n hn) (mem_succ_iff_pred hn) hz hp
  obtain ⟨S, hS, hSv⟩ := exists_graph (X := finSeq Y) (Y := Y) (fun p => S' ‘ (consSeq P z p))
    (by unfold consSeq; clear * -; definability) fun p hp => by
      obtain ⟨n, hn, hp⟩ := mem_finSeq_iff.1 hp
      exact value_mem hS' (mem_finSeq_iff.2 ⟨_, ω_succ_closed hn, hcf n hn p hp⟩)
  refine ⟨S, hS, fun x hx hf => ?_⟩
  have hx' : consSeq P z x ∈ Y ^ (ω : M) := consSeq_mem hP (subset_refl _) mem_ω_iff_pred hz hx
  have h0 : (consSeq P z x) ‘ 0 = z := value_eq hx' ((kpair_mem_consSeq hP).2 (.inl ⟨rfl, rfl⟩))
  have hs : ∀ n ∈ (ω : M), (consSeq P z x) ‘ (succ n) = x ‘ n := fun n hn =>
    value_eq hx' ((kpair_mem_consSeq hP).2 (.inr ⟨n, hn, rfl, kpair_value_mem hx hn⟩))
  have hr : ∀ n ∈ (ω : M), (consSeq P z x) ↾ (succ n) = consSeq P z (x ↾ n) := fun n hn => by
    have h₁ := hcf n hn _ (restrict_mem_function hx hn)
    refine seq_ext (restrict_mem_function hx' (ω_succ_closed hn)) h₁ fun i hi => ?_
    rw [value_restrict hx' (ω_succ_closed hn) hi]
    rcases (mem_succ_iff_pred hn i).1 hi with rfl | ⟨k, hk, rfl⟩
    · rw [h0]; exact (value_eq h₁ ((kpair_mem_consSeq hP).2 (.inl ⟨rfl, rfl⟩))).symm
    · have hkω := subset_omega_of_mem n hn k hk
      rw [hs k hkω]
      refine (value_eq h₁ ((kpair_mem_consSeq hP).2 (.inr ⟨k, hkω, rfl, ?_⟩))).symm
      exact kpair_mem_restrict_iff.2 ⟨kpair_value_mem hx hkω, hk⟩
  have hxA := hA' _ (h _ hx' fun m hm he => by
    rcases zero_or_succ m hm with rfl | ⟨n, hn, rfl⟩
    · rw [h0, ← hz₀, zero_def, restrict_empty_eq]
    · rw [hs n hn, hf n hn ((succ_mem_evens_iff hM hn).1 he), hr n hn]
      exact value_eq hS ((hSv _ _).2 ⟨restrict_mem_finSeq hx hn, rfl⟩))
  have : compose σ (consSeq P z x) = x := play_ext (hσ.shift_mem hx') hx fun n hn => by
    rw [hσ.shift_value hx' hn, hs n hn]
  rwa [this] at hxA

end ADPlus
