import ADPlus.BestMovePlays

/-!
# Lemma P

`best_wins`: if player I has a winning strategy in the game on the countable set `Y`, and in the
play `x` all moves of player I are best moves whenever there is a best move, then `x ∈ A`. This is
the main step in the proof of Moschovakis's third periodicity theorem.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The limit -/

/-- A sequence of plays with nonincreasing values of the scale converges to an element of `A`. -/
lemma IsScale.lim_of_le {γ Y A φ d x X : M} (hφ : IsScale γ A φ) (hd : IsDbl d) (hYγ : Y ⊆ γ)
    (hx : x ∈ Y ^ (ω : M)) (hA : ∀ k ∈ (ω : M), X ‘ k ∈ A)
    (hX : ∀ k ∈ (ω : M), (X ‘ k) ↾ (d ‘ k) = x ↾ (d ‘ k))
    (hle : ∀ k ∈ (ω : M), φ ‘ ⟨k, X ‘ k⟩ₖ ∉ φ ‘ ⟨k, X ‘ (succ k)⟩ₖ) : x ∈ A := by
  refine hφ.lim X x (mem_function_of_mem_function_of_subset hx hYγ) hA (fun n hn => ?_)
    fun n hn => ?_
  · refine ⟨n, hn, fun k hk hnk => ?_⟩
    have hsub := subset_trans hnk (hd.self_sub k hk)
    rw [← restrict_restrict_of_subset hsub, hX k hk, restrict_restrict_of_subset hsub]
  · obtain ⟨S, hS⟩ := separation_exists (ω : M) (fun k => n ⊆ k) (by clear * -; definability)
    obtain ⟨N, hN, hmin⟩ := exists_least_value (S := S) (fun k => φ ‘ ⟨n, X ‘ k⟩ₖ)
      (by clear * -; definability) (fun k hk => hφ.ord n hn _ (hA k ((hS k).1 hk).1))
      ⟨n, (hS n).2 ⟨hn, subset_refl _⟩⟩
    obtain ⟨hNω, hnN⟩ := (hS N).1 hN
    refine ⟨N, hNω, ?_⟩
    apply naturalNumber_induction
    · clear * -; definability
    · intro h
      rw [show N = 0 from subset_antisymm h (by simp [zero_def])]
    · intro k hk ih h
      have := IsOrdinal.nat hNω
      have := IsOrdinal.nat (ω_succ_closed hk)
      rcases IsOrdinal.subset_iff.1 h with rfl | h
      · rfl
      have hNk : N ⊆ k := sub_of_not_mem hNω hk fun hkN => by
        rcases mem_succ_iff.1 h with rfl | h
        · exact mem_irrefl _ hkN
        · exact mem_irrefl _ ((IsOrdinal.nat hNω).transitive _ hkN _ h)
      have hnk := subset_trans hnN hNk
      have ih := ih hNk
      have hk' := ω_succ_closed hk
      have h₁ : φ ‘ ⟨n, X ‘ k⟩ₖ ∉ φ ‘ ⟨n, X ‘ (succ k)⟩ₖ := fun h' =>
        hle k hk (hφ.mono k hk n hn hnk _ (hA _ hk') _ (hA k hk) h')
      have h₂ := hmin _ ((hS _).2 ⟨hk', subset_trans hnk fun z hz => mem_succ_iff.2 (.inr hz)⟩)
      rw [ih] at h₁
      have := hφ.ord n hn _ (hA _ hk')
      have := hφ.ord n hn _ (hA _ hNω)
      rcases IsOrdinal.mem_trichotomy (α := φ ‘ ⟨n, X ‘ (succ k)⟩ₖ) (β := φ ‘ ⟨n, X ‘ N⟩ₖ)
        with h' | h' | h'
      exacts [absurd h' h₂, h', absurd h' h₁]

/-! ### Lemma P -/

lemma wonF_kdefinable (Y A φ : M) :
    KDef₅ (Set.univ : Set M) (fun k n u v τ => WonF Y A φ k n u v τ) := by
  have h₁ := followsF_kdefinable (M := M)
  have h₂ := winF_kdefinable A φ
  have h₃ := kelem_univ A; have h₄ := kelem_univ φ; have h₅ := kelem_univ Y
  unfold WonF; kdefinability

/-- Strategies for all comparison games that `F` wins and that start with positions `u_k ⊆ x`. -/
lemma exists_strategies (hDC : DCReal M) {Y : M} (hY : ∃ e, Enumerates e Y) (A φ d x : M) :
    ∃ T ∈ (Y ^ finSeq Y) ^ ((ω : M) ×ˢ finSeq Y), ∀ k ∈ (ω : M), ∀ v ∈ finSeq Y,
      (∃ τ ∈ Y ^ finSeq Y, WonF Y A φ k (succ (d ‘ k)) (x ↾ (succ (d ‘ k))) v τ) →
        WonF Y A φ k (succ (d ‘ k)) (x ↾ (succ (d ‘ k))) v (T ‘ ⟨k, v⟩ₖ) := by
  have hfs := exists_isEnum_finSeq hY
  obtain ⟨y₀, hy₀⟩ := hY.elim fun e he => he.nonempty
  obtain ⟨τ₀, hτ₀, -⟩ := exists_graph (X := finSeq Y) (Y := Y) (fun _ => y₀) (by definability)
    fun _ _ => hy₀
  let W : M → M → Prop := fun p τ => WonF Y A φ (kpair.π₁ p) (succ (d ‘ (kpair.π₁ p)))
    (x ↾ (succ (d ‘ (kpair.π₁ p)))) (kpair.π₂ p) τ
  have hW : KDef₂ (Set.univ : Set M) W := by
    have h₀ := wonF_kdefinable Y A φ
    have h₁ := kelem_univ d; have h₂ := kelem_univ x
    have h₃ := kelem_univ A; have h₄ := kelem_univ φ; have h₅ := kelem_univ Y
    exact KDef₅.comp (P := fun k n u v τ => WonF Y A φ k n u v τ) (by kdefinability)
      (by kdefinability) (by kdefinability) (by kdefinability) (by kdefinability)
  obtain ⟨T, hT, h⟩ := hDC.choose_on (exists_isEnum_prod ⟨_, isEnum_omega⟩ hfs)
    (isRealImage_functions hfs hY) ⟨τ₀, hτ₀⟩
    (fun p τ => (∃ τ' ∈ Y ^ finSeq Y, W p τ') → W p τ) (by
      have h₅ := kelem_univ Y
      have : KDef₂ (Set.univ : Set M) (fun p τ => (∃ τ' ∈ Y ^ finSeq Y, W p τ') → W p τ) := by
        clear_value W; clear * - hW h₅; kdefinability
      exact KDef.definable this) fun p _ => by
        by_cases h : ∃ τ' ∈ Y ^ finSeq Y, W p τ'
        · obtain ⟨τ, hτ, h'⟩ := h; exact ⟨τ, hτ, fun _ => h'⟩
        · exact ⟨τ₀, hτ₀, fun h' => absurd h' h⟩
  refine ⟨T, hT, fun k hk v hv hex => ?_⟩
  have := h _ (kpair_mem_iff.2 ⟨hk, hv⟩)
  simp only [W, kpair.π₁_kpair, kpair.π₂_kpair] at this
  exact this hex

/-- If all initial segments of `x` of odd length are best positions, then `x ∈ A`. -/
theorem mem_of_best (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {Y : M}
    (hY : ∃ e, Enumerates e Y) {γ A φ d x : M} (hYγ : Y ⊆ γ) (hφ : IsScale γ A φ) (hd : IsDbl d)
    (hx : x ∈ Y ^ (ω : M)) (hpos : PosI Y A 0 ∅)
    (hbest : ∀ k ∈ (ω : M), Best Y A φ d k (x ↾ (succ (d ‘ k)))) : x ∈ A := by
  obtain ⟨w, hw, hwin⟩ := hpos
  obtain ⟨T, hT, hTv⟩ := exists_strategies hDC hY A φ d x
  obtain ⟨X, hX, h₁, h₂, h₃⟩ := exists_plays_best hM hd hx hw hT
  have hrow : ∀ k ∈ (ω : M), X ‘ k ∈ Y ^ (ω : M) := fun k hk => value_mem hX hk
  have hr0 : (X ‘ 0) ↾ (0 : M) = ∅ := by rw [zero_def, restrict_empty_eq]
  have hsucc : ∀ k, d ‘ k ⊆ succ (d ‘ k) := fun k z hz => mem_succ_iff.2 (.inr hz)
  -- if `x_k` has a winning position of length `2k + 1`, then `F` wins the comparison game
  have hkey : ∀ k ∈ (ω : M), PosI Y A (succ (d ‘ k)) ((X ‘ k) ↾ (succ (d ‘ k))) →
      WonF Y A φ k (succ (d ‘ k)) (x ↾ (succ (d ‘ k))) ((X ‘ k) ↾ (succ (d ‘ k)))
        (T ‘ ⟨k, (X ‘ k) ↾ (succ (d ‘ k))⟩ₖ) := fun k hk hp => by
    refine hTv k hk _ (restrict_mem_finSeq (hrow k hk) (hd.mem_ω' hk)) ?_
    refine (hbest k hk).2 _ (restrict_mem_function (hrow k hk) (hd.mem_ω' hk)) ?_ hp
    rw [restrict_restrict_of_subset (hsucc k), restrict_restrict_of_subset (hsucc k), h₁ k hk]
  have hu : ∀ k ∈ (ω : M), (X ‘ (succ k)) ↾ (succ (d ‘ k)) = x ↾ (succ (d ‘ k)) := fun k hk => by
    have hsub : succ (d ‘ k) ⊆ d ‘ (succ k) := by
      rw [hd.succ k hk]; exact fun z hz => mem_succ_iff.2 (.inr hz)
    rw [← restrict_restrict_of_subset hsub, h₁ _ (ω_succ_closed hk),
      restrict_restrict_of_subset hsub]
  have hp : ∀ k ∈ (ω : M), PosI Y A (succ (d ‘ k)) ((X ‘ k) ↾ (succ (d ‘ k))) := by
    apply naturalNumber_induction
    · have := posI_kdefinable A
      have h₁ := kelem_univ Y; have h₂ := kelem_univ d; have h₃ := kelem_univ X
      have h₄ := kelem_univ A
      refine KDef.definable (K := Set.univ) (k := 1) ?_
      exact KDef₃.comp (P := fun Y n t => PosI Y A n t) (by kdefinability) (by kdefinability)
        (by kdefinability)
    · refine ⟨w, hw, WonI.restrict (n := 0) (by rw [hr0]; exact hwin) (hrow _ zero_mem_ω)
        (fun i hi _ he => h₂ i hi he) (hd.mem_ω' zero_mem_ω) (by simp [zero_def])⟩
    · intro k hk ih
      have hk' := ω_succ_closed hk
      refine WonF.posI hM hAD hY (value_mem hT (kpair_mem_iff.2 ⟨hk, restrict_mem_finSeq (hrow k hk)
        (hd.mem_ω' hk)⟩)) (hrow _ hk') (hrow _ hk) (hu k hk ▸ hkey k hk ih) (h₃ k hk)
        (hd.mem_ω' hk') ?_
      rw [hd.succ k hk]
      exact fun z hz => mem_succ_iff.2 (.inr (mem_succ_iff.2 (.inr hz)))
  have hwf : ∀ k ∈ (ω : M), WinF A φ k (X ‘ (succ k)) (X ‘ k) := fun k hk =>
    hkey k hk (hp k hk) _ (hrow _ (ω_succ_closed hk)) _ (hrow _ hk) (hu k hk) rfl (h₃ k hk)
  have hA : ∀ k ∈ (ω : M), X ‘ k ∈ A := fun k hk => by
    rcases zero_or_succ k hk with rfl | ⟨j, hj, rfl⟩
    · exact hwin _ (hrow _ hk) hr0 fun i hi _ he => h₂ i hi he
    · exact (hwf j hj).1
  exact hφ.lim_of_le hd hYγ hx hA h₁ fun k hk => (hwf k hk).2 (hA k hk)

/-- **Lemma P.** Suppose that player I has a winning strategy in the game on the countable set `Y`
with payoff `A`, and `A` has a scale. If in the play `x` player I plays a best move whenever there
is one, then `x ∈ A`. -/
theorem best_wins (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {Y : M}
    (hY : ∃ e, Enumerates e Y) {γ A φ d x : M} (hYγ : Y ⊆ γ) (hφ : IsScale γ A φ) (hd : IsDbl d)
    (hx : x ∈ Y ^ (ω : M)) (hpos : PosI Y A 0 ∅)
    (hbest : ∀ k ∈ (ω : M), (∃ u, u ↾ (d ‘ k) = x ↾ (d ‘ k) ∧ Best Y A φ d k u) →
      Best Y A φ d k (x ↾ (succ (d ‘ k)))) : x ∈ A := by
  have hstep : ∀ k ∈ (ω : M), PosI Y A (d ‘ k) (x ↾ (d ‘ k)) →
      Best Y A φ d k (x ↾ (succ (d ‘ k))) := fun k hk h => hbest k hk
    (exists_best hM hAD hDC hY hφ hd hk (restrict_mem_function hx (hd.mem_ω hk)) h)
  have hp : ∀ k ∈ (ω : M), PosI Y A (d ‘ k) (x ↾ (d ‘ k)) := by
    apply naturalNumber_induction
    · have := posI_kdefinable A
      have h₁ := kelem_univ Y; have h₂ := kelem_univ d; have h₃ := kelem_univ x
      have h₄ := kelem_univ A
      refine KDef.definable (K := Set.univ) (k := 1) ?_
      exact KDef₃.comp (P := fun Y n t => PosI Y A n t) (by kdefinability) (by kdefinability)
        (by kdefinability)
    · rw [hd.zero, zero_def, restrict_empty_eq, ← zero_def]; exact hpos
    · intro k hk ih
      rw [hd.succ k hk]
      exact (hstep k hk ih).1.2.odd (hd.odd hM hk)
  exact mem_of_best hM hAD hDC hY hYγ hφ hd hx hpos fun k hk => hstep k hk (hp k hk)

end ADPlus
