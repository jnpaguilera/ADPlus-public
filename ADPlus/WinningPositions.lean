import ADPlus.ComparisonGames

/-!
# Runs of the comparison game consist of winning positions

`WonF.posI`: if player `F` follows a winning strategy in a comparison game, then all positions of
the first play are winning for player I in the original game.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Parity -/

lemma zero_mem_evens (hM : M ⊨ ZF) : (0 : M) ∈ (evens : M) := mem_evens_iff.2 (isEvenNat_zero' hM)

lemma succ_mem_evens_iff (hM : M ⊨ ZF) {n : M} (hn : n ∈ (ω : M)) :
    succ n ∈ (evens : M) ↔ n ∈ (odds : M) := by
  rw [mem_evens_iff, mem_odds_iff, isEvenNat_succ hM (isOmega_iff.2 rfl) hn (isSucc_iff.2 rfl)]
  exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩

lemma succ_mem_odds_iff (hM : M ⊨ ZF) {n : M} (hn : n ∈ (ω : M)) :
    succ n ∈ (odds : M) ↔ n ∈ (evens : M) := by
  rw [mem_evens_iff, mem_odds_iff, isEvenNat_succ hM (isOmega_iff.2 rfl) hn (isSucc_iff.2 rfl),
    not_not]
  exact ⟨fun h => h.2, fun h => ⟨ω_succ_closed hn, h⟩⟩

lemma evens_sub {n : M} (h : n ∈ (evens : M)) : n ∈ (ω : M) := by
  rw [evens, mem_sep_iff] at h; exact h.1

lemma odds_sub {n : M} (h : n ∈ (odds : M)) : n ∈ (ω : M) := (mem_odds_iff.1 h).1

lemma zero_mem_of_odd (hM : M ⊨ ZF) {n : M} (h : n ∈ (odds : M)) : 0 ∈ n := by
  rcases zero_or_succ n (odds_sub h) with rfl | ⟨k, hk, rfl⟩
  · exact absurd (zero_mem_evens hM) (not_evens_of_odds h)
  · have := IsOrdinal.nat (ω_succ_closed hk)
    rcases IsOrdinal.mem_trichotomy (α := (0 : M)) (β := succ k) with h' | h' | h'
    · exact h'
    · exact absurd h'.symm (succ_ne_zero k)
    · exact absurd h' (by simp [zero_def])

/-! ### Playing a strategy of player II against a strategy of `F` -/

open Classical in
/-- The rule for `WonF.posI`: the play `1` is the play `x'` against the strategy `τ₂` of player II,
and the play `0` is the play `y'`. -/
noncomputable def ruleA (m x y τ τ₂ k i X : M) : M :=
  if k = 1 then (if i ∈ m then x ‘ i else if i ∈ (odds : M) then τ₂ ‘ ((mix x (X ‘ 1)) ↾ (succ i))
      else τ ‘ ((mix (X ‘ 1) (X ‘ 0)) ↾ (succ i)))
  else if (k = 0 ∧ i ∉ m) ∧ i ∈ (odds : M) then τ ‘ ((mix (X ‘ 1) (X ‘ 0)) ↾ (succ i)) else y ‘ i

lemma ruleA_kdefinable (m x y τ τ₂ : M) :
    KFun₃ (Set.univ : Set M) (fun k i X => ruleA m x y τ τ₂ k i X) := by
  have h₀ := mix_kdefinable (M := M)
  have h₁ := kelem_univ m; have h₂ := kelem_univ x; have h₃ := kelem_univ y
  have h₄ := kelem_univ τ; have h₅ := kelem_univ τ₂; have h₆ := kelem_univ (odds : M)
  change KDef (Set.univ : Set M) (k := 4) fun v => v 0 = ruleA m x y τ τ₂ (v 1) (v 2) (v 3)
  simp only [ruleA, eq_ite_iff]
  kdefinability

/-- If `F` has a winning strategy in a comparison game, then along every run according to it the
positions of the first play are winning for player I. -/
theorem WonF.posI (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : ∃ e, Enumerates e Y)
    {A φ k n x y τ m : M} (hτ : τ ∈ Y ^ finSeq Y) (hx : x ∈ Y ^ (ω : M)) (hy : y ∈ Y ^ (ω : M))
    (h : WonF Y A φ k n (x ↾ n) (y ↾ n) τ) (hf : FollowsF n τ x y) (hm : m ∈ (ω : M))
    (hnm : n ⊆ m) : PosI Y A m (x ↾ m) := by
  refine (hAD.posI_or hM hY A hm (x ↾ m)).resolve_right ?_
  rintro ⟨τ₂, hτ₂, hwin⟩
  have hn1 : (1 : M) ∈ (ω : M) := one_eq_succ_zero (M := M) ▸ ω_succ_closed zero_mem_ω
  have h10 : (1 : M) ≠ 0 := one_eq_succ_zero (M := M) ▸ succ_ne_zero 0
  have hrow : ∀ {X}, X ∈ (Y ^ (ω : M)) ^ (ω : M) → ∀ {k}, k ∈ (ω : M) → X ‘ k ∈ Y ^ (ω : M) :=
    fun hX _ hk => value_mem hX hk
  obtain ⟨X, hX, hXv⟩ := exists_plays (Y := Y) ⟨_, value_mem hx zero_mem_ω⟩
    (fun k i X => ruleA m x y τ τ₂ k i X) (KDef.definable (ruleA_kdefinable m x y τ τ₂))
    (fun k hk i hi X hX => by
      have h₀ := hrow hX zero_mem_ω
      have h₁ := hrow hX hn1
      have hi' := ω_succ_closed hi
      simp only [ruleA]
      split_ifs
      · exact value_mem hx hi
      · exact value_mem hτ₂ (restrict_mem_finSeq (mix_mem hx h₁) hi')
      · exact value_mem hτ (restrict_mem_finSeq (mix_mem h₁ h₀) hi')
      · exact value_mem hτ (restrict_mem_finSeq (mix_mem h₁ h₀) hi')
      · exact value_mem hy hi)
    (fun k hk i hi X hX X' hX' hag => by
      have h₀ := hrow hX zero_mem_ω
      have h₁ := hrow hX hn1
      have h₀' := hrow hX' zero_mem_ω
      have h₁' := hrow hX' hn1
      have hi' := ω_succ_closed hi
      have hlt : ∀ j ∈ succ i, j ∈ i ∨ j = i := fun j hj => (mem_succ_iff.1 hj).symm
      have hjω : ∀ j ∈ succ i, j ∈ (ω : M) := subset_omega_of_mem _ hi'
      simp only [ruleA]
      split_ifs with c₁ c₂ c₃ c₄
      · rfl
      · congr 1
        refine mix_restrict_eq hx h₁ hx h₁' hi' (fun _ _ _ => rfl) fun j hj he => ?_
        rcases hlt j hj with hj' | rfl
        · exact hag _ hn1 _ (hjω j hj) (.inl hj')
        · exact absurd he (not_evens_of_odds c₃)
      · have he : i ∈ (evens : M) := (evens_or_odds hi).resolve_right c₃
        congr 1
        refine mix_restrict_eq h₁ h₀ h₁' h₀' hi' (fun j hj ho => ?_) fun j hj _ => ?_
        · rcases hlt j hj with hj' | rfl
          · exact hag _ hn1 _ (hjω j hj) (.inl hj')
          · exact absurd ho c₃
        · refine hag _ zero_mem_ω _ (hjω j hj) ((hlt j hj).imp id fun h' => ⟨h', .inl ⟨he, ?_⟩⟩)
          rw [c₁, one_eq_succ_zero]
      · congr 1
        refine mix_restrict_eq h₁ h₀ h₁' h₀' hi' (fun j hj _ => ?_) fun j hj he => ?_
        · refine hag _ hn1 _ (hjω j hj) ((hlt j hj).imp id fun h' => ⟨h', .inr ⟨c₄.2, ?_, ?_⟩⟩)
          · rw [c₄.1.1]; exact zero_mem_of_odd hM c₄.2
          · rw [c₄.1.1, one_eq_succ_zero]
        · rcases hlt j hj with hj' | rfl
          · exact hag _ zero_mem_ω _ (hjω j hj) (.inl hj')
          · exact absurd he (not_evens_of_odds c₄.2)
      · rfl)
  have h₀ := hrow hX zero_mem_ω
  have h₁ := hrow hX hn1
  -- the play `x' = X(1)` and the play `y' = X(0)`
  have e₁ : ∀ i ∈ m, (X ‘ 1) ‘ i = x ‘ i := fun i hi => by
    rw [hXv _ hn1 i (subset_omega_of_mem m hm i hi)]; simp [ruleA, hi]
  have e₂ : ∀ i ∈ m, (X ‘ 0) ‘ i = y ‘ i := fun i hi => by
    rw [hXv _ zero_mem_ω i (subset_omega_of_mem m hm i hi)]; simp [ruleA, hi, h10.symm]
  have hfol : FollowsF n τ (X ‘ 1) (X ‘ 0) := fun i hi hin => by
    have hi' := ω_succ_closed hi
    by_cases him : i ∈ m
    · have hsub : ∀ j ∈ succ i, j ∈ m := fun j hj => by
        rcases mem_succ_iff.1 hj with rfl | hj
        exacts [him, (IsOrdinal.nat hm).transitive _ him _ hj]
      have : (mix (X ‘ 1) (X ‘ 0)) ↾ (succ i) = (mix x y) ↾ (succ i) :=
        mix_restrict_eq h₁ h₀ hx hy hi' (fun j hj _ => e₁ j (hsub j hj)) fun j hj _ =>
          e₂ j (hsub j hj)
      rw [this, ← hf i hi hin]
      rcases evens_or_odds hi with he | ho
      · rw [mix_even h₀ h₁ hi he, mix_even hy hx hi he, e₁ i him]
      · rw [mix_odd h₀ h₁ hi ho, mix_odd hy hx hi ho, e₂ i him]
    · rcases evens_or_odds hi with he | ho
      · have ho : i ∉ (odds : M) := fun ho => not_evens_of_odds ho he
        rw [mix_even h₀ h₁ hi he, hXv _ hn1 i hi]
        simp [ruleA, him, ho]
      · rw [mix_odd h₀ h₁ hi ho, hXv _ zero_mem_ω i hi]
        simp [ruleA, him, ho, h10.symm]
  have hr₁ : (X ‘ 1) ↾ m = x ↾ m := restrict_eq_of_agree h₁ hx hm e₁
  have hr₀ : (X ‘ 0) ↾ m = y ↾ m := restrict_eq_of_agree h₀ hy hm e₂
  have hA := (h _ h₁ _ h₀ (by rw [← restrict_restrict_of_subset hnm, hr₁,
    restrict_restrict_of_subset hnm]) (by rw [← restrict_restrict_of_subset hnm, hr₀,
    restrict_restrict_of_subset hnm]) hfol).1
  refine hwin _ (mix_mem hx h₁) _ h₁ hr₁ (fun i hi _ he => mix_even hx h₁ hi he)
    (fun i hi him ho => ?_) hA
  rw [hXv _ hn1 i hi]
  simp [ruleA, him, ho]

end ADPlus
