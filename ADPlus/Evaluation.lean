import ADPlus.Wadge

/-!
# Determinacy in functional form, and Wadge's lemma

Let `c` be an injection of the finite sequences of natural numbers into `ω`. A real `s` then codes
two functions on the reals: the `n`th digit of `LI c s w` is `s(c(w ↾ n))`, and that of `LII c s w`
is `s(c(w ↾ (n + 1)))`. These are the responses of a player who moves first, respectively second, to
the moves `w` of the opponent.

`AD.functional`: under `AD`, for every relation `P` on the reals that is definable in the model,
either some `LI c s` satisfies `P (LI c s w) w` for all `w`, or some `LII c t` satisfies
`¬ P x (LII c t x)` for all `x`. Wadge's lemma is `AD.wadge`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

section evaluation

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def LI (c s w : M) : M := {p ∈ (ω : M) ×ˢ (ω : M) ; ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ n))⟩ₖ}
noncomputable def LII (c s w : M) : M :=
  {p ∈ (ω : M) ×ˢ (ω : M) ; ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ (succ n)))⟩ₖ}

/-- least preimage: an injection from finite sequences to `ω` -/
lemma exists_injection : ∃ c ∈ (ω : M) ^ finSeq (ω : M), ∀ s ∈ finSeq (ω : M),
    ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t := by
  obtain ⟨e, he, hes⟩ := exists_enumeration (M := M)
  let Q : M → M → Prop := fun s u => u ∈ (ω : M) ∧ ⟨u, s⟩ₖ ∈ e ∧ ∀ v ∈ u, ⟨v, s⟩ₖ ∉ e
  have hQ : ℒₛₑₜ-relation Q := by unfold Q; clear * -; definability
  have hex : ∀ s ∈ finSeq (ω : M), ∃ u, Q s u := fun s hs => by
    obtain ⟨u, hu, hus⟩ := hes s hs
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
  obtain ⟨c, hc⟩ := separation_exists (finSeq (ω : M) ×ˢ (ω : M))
    (fun p => ∃ s u, p = ⟨s, u⟩ₖ ∧ Q s u) (by clear * - hQ; definability)
  have hc' : ∀ s u, ⟨s, u⟩ₖ ∈ c ↔ s ∈ finSeq (ω : M) ∧ Q s u := fun s u => by
    rw [hc, kpair_mem_iff]
    constructor
    · rintro ⟨⟨hs, -⟩, s', u', h, h'⟩; obtain ⟨rfl, rfl⟩ := kpair_iff.1 h; exact ⟨hs, h'⟩
    · rintro ⟨hs, h⟩; exact ⟨⟨hs, h.1⟩, s, u, rfl, h⟩
  have hcf : c ∈ (ω : M) ^ finSeq (ω : M) := mem_function.intro (fun p hp => ((hc p).1 hp).1)
    fun s hs => by
      obtain ⟨u, hu⟩ := hex s hs
      exact ⟨u, (hc' s u).2 ⟨hs, hu⟩, fun v hv => huniq s v u ((hc' s v).1 hv).2 hu⟩
  refine ⟨c, hcf, fun s hs t ht h => ?_⟩
  have h₁ := ((hc' _ _).1 (kpair_value_mem hcf hs)).2.2.1
  have h₂ := ((hc' _ _).1 (kpair_value_mem hcf ht)).2.2.1
  exact he _ _ _ h₁ (h ▸ h₂)

/-- `d₀(k) = 2k`, `d₁(k) = 2k + 1`, `h(n) = ⌊n / 2⌋` -/
structure IsParity (d₀ d₁ h : M) : Prop where
  m₀ : d₀ ∈ (ω : M) ^ (ω : M)
  m₁ : d₁ ∈ (ω : M) ^ (ω : M)
  mh : h ∈ (ω : M) ^ (ω : M)
  even : ∀ k ∈ (ω : M), IsEvenNat (d₀ ‘ k)
  odd : ∀ k ∈ (ω : M), ¬ IsEvenNat (d₁ ‘ k)
  h₀ : ∀ k ∈ (ω : M), h ‘ (d₀ ‘ k) = k
  h₁ : ∀ k ∈ (ω : M), h ‘ (d₁ ‘ k) = k
  b₀ : ∀ n ∈ (ω : M), ∀ k ∈ d₀ ‘ n, h ‘ k ∈ n
  b₁ : ∀ n ∈ (ω : M), ∀ k ∈ d₁ ‘ n, h ‘ k ∈ succ n

set_option maxHeartbeats 1000000 in
theorem exists_parity (hM : M ⊨ ZF) : ∃ d₀ d₁ h : M, IsParity d₀ d₁ h := by
  obtain ⟨F, hF, hFr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun x => succ (succ x))
    (by definability) fun x hx => ω_succ_closed (ω_succ_closed hx)
  obtain ⟨d, hd, hd0, hds⟩ := exists_iterate hF zero_mem_ω
  have hstep : ∀ n ∈ (ω : M), d ‘ (succ n) = succ (succ (d ‘ n)) := fun n hn => by
    rw [hds n hn, value_eq hF ((hFr _ _).2 ⟨value_mem hd hn, rfl⟩)]
  obtain ⟨e, he, her⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun x => succ (d ‘ x))
    (by definability) fun x hx => ω_succ_closed (value_mem hd hx)
  have hev : ∀ n ∈ (ω : M), e ‘ n = succ (d ‘ n) := fun n hn =>
    value_eq he ((her _ _).2 ⟨hn, rfl⟩)
  have hsucc : ∀ n ∈ (ω : M), (IsEvenNat (succ n) ↔ ¬ IsEvenNat n) := fun n hn =>
    isEvenNat_succ hM (isOmega_iff.2 rfl) hn (isSucc_iff.2 rfl)
  have heven : ∀ k ∈ (ω : M), d ‘ k ∈ (evens : M) := by
    apply naturalNumber_induction
    · clear * -; definability
    · rw [hd0]; exact mem_evens_iff.2 (isEvenNat_zero' hM)
    · intro k hk ih
      rw [hstep k hk, mem_evens_iff, hsucc _ (ω_succ_closed (value_mem hd hk)),
        hsucc _ (value_mem hd hk), not_not]
      exact mem_evens_iff.1 ih
  have hodd : ∀ k ∈ (ω : M), ¬ IsEvenNat (e ‘ k) := fun k hk => by
    rw [hev k hk, hsucc _ (value_mem hd hk), not_not]; exact mem_evens_iff.1 (heven k hk)
  have hlow : ∀ n ∈ (ω : M), ∀ m ∈ d ‘ n, ∃ i ∈ n, m = d ‘ i ∨ m = e ‘ i := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro m hm; rw [hd0] at hm; simp [zero_def] at hm
    · intro n hn ih m hm
      rw [hstep n hn] at hm
      rcases mem_succ_iff.1 hm with rfl | hm
      · exact ⟨n, by simp, .inr (hev n hn).symm⟩
      · rcases mem_succ_iff.1 hm with rfl | hm
        · exact ⟨n, by simp, .inl rfl⟩
        · obtain ⟨i, hi, h⟩ := ih m hm
          exact ⟨i, mem_succ_iff.2 (.inr hi), h⟩
  have hmono : ∀ n ∈ (ω : M), ∀ i ∈ n, d ‘ i ∈ d ‘ n := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro i hi; simp [zero_def] at hi
    · intro n hn ih i hi
      rw [hstep n hn]
      rcases mem_succ_iff.1 hi with rfl | hi
      · simp [mem_succ_iff]
      · simp [mem_succ_iff, ih i hi]
  have hall : ∀ n ∈ (ω : M), ∃ i ∈ (ω : M), n = d ‘ i ∨ n = e ‘ i := by
    apply naturalNumber_induction
    · clear * -; definability
    · exact ⟨0, zero_mem_ω, .inl hd0.symm⟩
    · rintro n hn ⟨i, hi, rfl | rfl⟩
      · exact ⟨i, hi, .inr (hev i hi).symm⟩
      · exact ⟨succ i, ω_succ_closed hi, .inl (by rw [hstep i hi, hev i hi])⟩
  have hinj : ∀ k ∈ (ω : M), ∀ l ∈ (ω : M), d ‘ k = d ‘ l → k = l := fun k hk l hl h => by
    have := IsOrdinal.nat hk; have := IsOrdinal.nat hl
    rcases IsOrdinal.mem_trichotomy (α := k) (β := l) with h' | h' | h'
    · exact absurd (h ▸ hmono l hl k h') (mem_irrefl _)
    · exact h'
    · exact absurd (h ▸ hmono k hk l h') (mem_irrefl _)
  obtain ⟨g, hg⟩ := separation_exists ((ω : M) ×ˢ (ω : M))
    (fun p => ∃ k, p = ⟨d ‘ k, k⟩ₖ ∨ p = ⟨e ‘ k, k⟩ₖ) (by clear * -; definability)
  have hg' : ∀ n k, ⟨n, k⟩ₖ ∈ g ↔ n ∈ (ω : M) ∧ k ∈ (ω : M) ∧ (n = d ‘ k ∨ n = e ‘ k) := by
    intro n k
    rw [hg, kpair_mem_iff, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨k', h | h⟩ <;> obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl); exacts [⟨k, .inl rfl⟩, ⟨k, .inr rfl⟩]
  have huniq : ∀ n k l, ⟨n, k⟩ₖ ∈ g → ⟨n, l⟩ₖ ∈ g → k = l := by
    intro n k l h h'
    obtain ⟨-, hk, h⟩ := (hg' _ _).1 h
    obtain ⟨-, hl, h'⟩ := (hg' _ _).1 h'
    rcases h with rfl | rfl <;> rcases h' with h' | h'
    · exact hinj k hk l hl h'
    · exact absurd (h' ▸ mem_evens_iff.1 (heven k hk)) (hodd l hl)
    · exact absurd (h' ▸ mem_evens_iff.1 (heven l hl) : IsEvenNat (e ‘ k)) (hodd k hk)
    · rw [hev k hk, hev l hl, succ_inj] at h'; exact hinj k hk l hl h'
  have hgf : g ∈ (ω : M) ^ (ω : M) := by
    refine mem_function.intro (fun p hp => ((hg p).1 hp).1) fun n hn => ?_
    obtain ⟨i, hiω, h⟩ := hall n hn
    exact ⟨i, (hg' _ _).2 ⟨hn, hiω, h⟩, fun l hl => huniq n l i hl ((hg' _ _).2 ⟨hn, hiω, h⟩)⟩
  have hv₀ : ∀ k ∈ (ω : M), g ‘ (d ‘ k) = k := fun k hk =>
    value_eq hgf ((hg' _ _).2 ⟨value_mem hd hk, hk, .inl rfl⟩)
  have hv₁ : ∀ k ∈ (ω : M), g ‘ (e ‘ k) = k := fun k hk =>
    value_eq hgf ((hg' _ _).2 ⟨value_mem he hk, hk, .inr rfl⟩)
  have hb : ∀ n ∈ (ω : M), ∀ k ∈ d ‘ n, g ‘ k ∈ n := fun n hn k hk => by
    obtain ⟨i, hi, rfl | rfl⟩ := hlow n hn k hk
    · rwa [hv₀ i (subset_omega_of_mem n hn i hi)]
    · rwa [hv₁ i (subset_omega_of_mem n hn i hi)]
  refine ⟨d, e, g, hd, he, hgf, fun k hk => mem_evens_iff.1 (heven k hk), hodd, hv₀, hv₁, hb,
    fun n hn k hk => ?_⟩
  rw [hev n hn] at hk
  rcases mem_succ_iff.1 hk with rfl | hk
  · rw [hv₀ n hn]; simp
  · exact mem_succ_iff.2 (.inr (hb n hn k hk))

/-- A strategy `σ` for the player who moves at the stages in `T` is coded by a real `s`. Here `D(n)`
is the stage of the `n`th move of this player, and `κ(n)` the number of moves of the opponent
before it. -/
theorem exists_code_strategy {T D h c σ : M} (κ : M → M) (hκ : ℒₛₑₜ-function₁ κ)
    (hκω : ∀ n ∈ (ω : M), κ n ∈ (ω : M))
    (hκi : ∀ n ∈ (ω : M), ∀ m ∈ (ω : M), κ n = κ m → n = m)
    (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
    (hD : D ∈ (ω : M) ^ (ω : M)) (hh : h ∈ (ω : M) ^ (ω : M)) (hDT : ∀ n ∈ (ω : M), D ‘ n ∈ T)
    (hb : ∀ n ∈ (ω : M), ∀ k ∈ D ‘ n, h ‘ k ∈ κ n) (hσ : σ ∈ (ω : M) ^ finSeq (ω : M)) :
    ∃ s ∈ (ω : M) ^ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M), ∃ q ∈ (ω : M) ^ (ω : M),
      (∀ n ∈ (ω : M), n ∈ T → ⟨q ↾ n, q ‘ n⟩ₖ ∈ σ) ∧
      (∀ n ∈ (ω : M), n ∉ T → q ‘ n = w ‘ (h ‘ n)) ∧
      ∀ n ∈ (ω : M), q ‘ (D ‘ n) = s ‘ (c ‘ (w ↾ (κ n))) := by
  let i : M := identity ω
  have hi : i ∈ (ω : M) ^ (ω : M) := identity_mem_function ω
  have hiv : ∀ n ∈ (ω : M), i ‘ n = n := fun n hn => value_eq hi (by simp [i, hn])
  let Q : M → M → Prop := fun m v => ∃ w ∈ (ω : M) ^ (ω : M), ∃ n ∈ (ω : M),
    ∃ q ∈ (ω : M) ^ (ω : M),
    m = c ‘ (w ↾ (κ n)) ∧ Shadows T σ i (compose h w) q ω ∧ v = q ‘ (D ‘ n)
  have hQd : ℒₛₑₜ-relation Q := by
    unfold Q Shadows
    clear * - hκ
    refine .exs (.and ?_ (.exs (.and ?_ (.exs (.and ?_ (.and ?_ (.and ?_ ?_))))))) <;> definability
  have hval : ∀ w ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), ∀ q ∈ (ω : M) ^ (ω : M),
      Shadows T σ i (compose h w) q ω → q ‘ (D ‘ n) = σ ‘ (q ↾ (D ‘ n)) := fun w _ n hn q _ hs =>
    (hs _ (value_mem hD hn)).1 (hDT n hn)
  have hQu : ∀ m v v', Q m v → Q m v' → v = v' := by
    rintro m v v' ⟨w, hw, n, hn, q, hq, rfl, hs, rfl⟩ ⟨w', hw', n', hn', q', hq', hm, hs', rfl⟩
    have hκn := hκω n hn; have hκn' := hκω n' hn'
    have hr := hci _ (restrict_mem_finSeq hw hκn) _ (restrict_mem_finSeq hw' hκn') hm
    have hnn : n = n' := hκi n hn n' hn' (by
      have := congrArg domain hr
      rwa [domain_restrict_of_play hw hκn, domain_restrict_of_play hw' hκn'] at this)
    subst hnn
    have hDn := value_mem hD hn
    have hsub := subset_omega_of_mem _ hDn
    rw [hval w hw n hn q hq hs, hval w' hw' n hn q' hq' hs']
    rw [Shadows.restrict_eq hq hq' hDn (fun k hk => hs k (hsub k hk))
      (fun k hk => hs' k (hsub k hk))
      fun k hk => ?_]
    have hkω := hsub k hk
    rw [value_compose hh hw hkω, value_compose hh hw' hkω]
    rw [← value_restrict hw hκn (hb n hn k hk), hr, value_restrict hw' hκn (hb n hn k hk)]
  obtain ⟨s, hs⟩ := separation_exists ((ω : M) ×ˢ (ω : M))
    (fun p => ∃ m v, p = ⟨m, v⟩ₖ ∧ (Q m v ∨ ((∀ v', ¬ Q m v') ∧ v = 0)))
    (by clear * - hQd; definability)
  have hs' : ∀ m v, ⟨m, v⟩ₖ ∈ s ↔ (m ∈ (ω : M) ∧ v ∈ (ω : M)) ∧
      (Q m v ∨ ((∀ v', ¬ Q m v') ∧ v = 0)) := fun m v => by
    rw [hs, kpair_mem_iff]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨m, v, rfl, h⟩⟩
    rintro ⟨m', v', h, h'⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact h'
  have hQω : ∀ m v, Q m v → v ∈ (ω : M) := by
    rintro m v ⟨w, hw, n, hn, q, hq, -, -, rfl⟩
    exact value_mem hq (value_mem hD hn)
  have hsf : s ∈ (ω : M) ^ (ω : M) := by
    refine mem_function.intro (fun p hp => ((hs p).1 hp).1) fun m hm => ?_
    by_cases hex : ∃ v, Q m v
    · obtain ⟨v, hv⟩ := hex
      refine ⟨v, (hs' _ _).2 ⟨⟨hm, hQω _ _ hv⟩, .inl hv⟩, fun v' h' => ?_⟩
      rcases ((hs' _ _).1 h').2 with h | ⟨h, -⟩
      · exact hQu m _ _ h hv
      · exact absurd hv (h v)
    · have hex' : ∀ v, ¬ Q m v := fun v hv => hex ⟨v, hv⟩
      refine ⟨0, (hs' _ _).2 ⟨⟨hm, zero_mem_ω⟩, .inr ⟨hex', rfl⟩⟩, fun v' h' => ?_⟩
      rcases ((hs' _ _).1 h').2 with h | ⟨-, h⟩
      · exact absurd h (hex' _)
      · exact h
  refine ⟨s, hsf, fun w hw => ?_⟩
  obtain ⟨q, hq, hsh⟩ := exists_shadow (T := T) (c := i) (u := compose h w) hσ hi
    (subset_refl (ω : M)) fun k hk => value_mem (compose_function hh hw) hk
  refine ⟨q, hq, fun n hn hT => ?_, fun n hn hT => ?_, fun n hn => ?_⟩
  · rw [(hsh n hn).1 hT]; exact kpair_value_mem hσ (restrict_mem_finSeq hq hn)
  · rw [(hsh n hn).2 hT, hiv _ (value_mem (compose_function hh hw) hn), value_compose hh hw hn]
  · refine (value_eq hsf ((hs' _ _).2 ⟨⟨value_mem hc (restrict_mem_finSeq hw (hκω n hn)),
      value_mem hq (value_mem hD hn)⟩, .inl ⟨w, hw, n, hn, q, hq, rfl, hsh, rfl⟩⟩)).symm

lemma eq_LI {c s w x : M} (hx : x ∈ (ω : M) ^ (ω : M))
    (h : ∀ n ∈ (ω : M), x ‘ n = s ‘ (c ‘ (w ↾ n))) : x = LI c s w := by
  ext p
  simp only [LI, mem_sep_iff]
  constructor
  · intro hp
    have hp' := subset_prod_of_mem_function hx p hp
    obtain ⟨n, hn, m, -, rfl⟩ := mem_prod_iff.1 hp'
    exact ⟨hp', n, by rw [← h n hn, value_eq hx hp]⟩
  · rintro ⟨hp, n, rfl⟩
    have hn := (kpair_mem_iff.1 hp).1
    rw [← h n hn]; exact kpair_value_mem hx hn
lemma eq_LII {c s w x : M} (hx : x ∈ (ω : M) ^ (ω : M))
    (h : ∀ n ∈ (ω : M), x ‘ n = s ‘ (c ‘ (w ↾ (succ n)))) : x = LII c s w := by
  ext p
  simp only [LII, mem_sep_iff]
  constructor
  · intro hp
    have hp' := subset_prod_of_mem_function hx p hp
    obtain ⟨n, hn, m, -, rfl⟩ := mem_prod_iff.1 hp'
    exact ⟨hp', n, by rw [← h n hn, value_eq hx hp]⟩
  · rintro ⟨hp, n, rfl⟩
    have hn := (kpair_mem_iff.1 hp).1
    rw [← h n hn]; exact kpair_value_mem hx hn

/-- **Determinacy in functional form.** -/
theorem AD.functional (hM : M ⊨ ZF) (hAD : AD M) {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
    (P : M → M → Prop) (hP : ℒₛₑₜ-relation P) :
    (∃ s ∈ (ω : M) ^ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M),
      LI c s w ∈ (ω : M) ^ (ω : M) ∧ P (LI c s w) w) ∨
    ∃ t ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
      LII c t x ∈ (ω : M) ^ (ω : M) ∧ ¬ P x (LII c t x) := by
  obtain ⟨d₀, d₁, h, hpar⟩ := exists_parity hM
  have hdisj₁ : ∀ k ∈ (ω : M), d₁ ‘ k ∉ (evens : M) := fun k hk h' =>
    hpar.odd k hk (mem_evens_iff.1 h')
  have hdisj₀ : ∀ k ∈ (ω : M), d₀ ‘ k ∉ (odds : M) := fun k hk h' =>
    (mem_odds_iff.1 h').2 (hpar.even k hk)
  obtain ⟨A, hA⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun p => P (compose d₀ p) (compose d₁ p))
    (by clear * - hP; definability)
  rcases hAD ω (isOmega_iff.2 rfl) A (fun p hp => isPlay_iff.2 ((hA p).1 hp).1) with
    ⟨σ, hσ, hwin⟩ | ⟨σ, hσ, hwin⟩
  · obtain ⟨s, hs, H⟩ := exists_code_strategy (T := evens) (fun n => n) (by definability)
      (fun _ h => h) (fun _ _ _ _ h => h) hc hci hpar.m₀ hpar.mh
      (fun n hn => mem_evens_iff.2 (hpar.even n hn)) hpar.b₀ (isStrategy_iff.1 hσ)
    refine .inl ⟨s, hs, fun w hw => ?_⟩
    obtain ⟨q, hq, h₁, h₂, h₃⟩ := H w hw
    have e₀ : compose d₀ q = LI c s w := eq_LI (compose_function hpar.m₀ hq) fun n hn => by
      rw [value_compose hpar.m₀ hq hn, h₃ n hn]
    have e₁ : compose d₁ q = w := play_ext (compose_function hpar.m₁ hq) hw fun n hn => by
      rw [value_compose hpar.m₁ hq hn, h₂ _ (value_mem hpar.m₁ hn) (hdisj₁ n hn), hpar.h₁ n hn]
    have hqA := hwin q (isPlay_iff.2 hq) fun w' n hw' hn hev => by
      obtain rfl := isOmega_iff.1 hw'
      exact followsAt_iff.2 ⟨q ‘ n, h₁ n hn (mem_evens_iff.2 hev), kpair_value_mem hq hn⟩
    have := ((hA q).1 hqA).2
    rw [e₀, e₁] at this
    exact ⟨e₀ ▸ compose_function hpar.m₀ hq, this⟩
  · obtain ⟨s, hs, H⟩ := exists_code_strategy (T := odds) (fun n => succ n) (by definability)
      (fun _ h => ω_succ_closed h) (fun _ _ _ _ h => succ_inj.1 h) hc hci hpar.m₁ hpar.mh
      (fun n hn => mem_odds_iff.2 ⟨value_mem hpar.m₁ hn, hpar.odd n hn⟩) hpar.b₁
      (isStrategy_iff.1 hσ)
    refine .inr ⟨s, hs, fun w hw => ?_⟩
    obtain ⟨q, hq, h₁, h₂, h₃⟩ := H w hw
    have e₀ : compose d₁ q = LII c s w := eq_LII (compose_function hpar.m₁ hq) fun n hn => by
      rw [value_compose hpar.m₁ hq hn, h₃ n hn]
    have e₁ : compose d₀ q = w := play_ext (compose_function hpar.m₀ hq) hw fun n hn => by
      rw [value_compose hpar.m₀ hq hn, h₂ _ (value_mem hpar.m₀ hn) (hdisj₀ n hn), hpar.h₀ n hn]
    have hqA := hwin q (isPlay_iff.2 hq) fun w' n hw' hn hev => by
      obtain rfl := isOmega_iff.1 hw'
      exact followsAt_iff.2 ⟨q ‘ n, h₁ n hn (mem_odds_iff.2 ⟨hn, hev⟩), kpair_value_mem hq hn⟩
    refine ⟨e₀ ▸ compose_function hpar.m₁ hq, fun hcon => hqA ((hA q).2 ⟨hq, ?_⟩)⟩
    rwa [e₀, e₁]

lemma mem_LI {c s w p : M} : p ∈ LI c s w ↔
    p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ n))⟩ₖ := by simp only [LI, mem_sep_iff]
lemma mem_LII {c s w p : M} : p ∈ LII c s w ↔
    p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ (succ n)))⟩ₖ := by
  simp only [LII, mem_sep_iff]


instance LI_definable : ℒₛₑₜ-function₃[M] LI := by
  have : ℒₛₑₜ-relation₄[M] (fun y c s w => ∀ p, p ∈ y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ n))⟩ₖ) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), LI, mem_sep_iff]
  exact Iff.rfl
instance LII_definable : ℒₛₑₜ-function₃[M] LII := by
  have : ℒₛₑₜ-relation₄[M] (fun y c s w => ∀ p, p ∈ y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ (succ n)))⟩ₖ) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), LII, mem_sep_iff]
  exact Iff.rfl


/-! ### Wadge's lemma -/

lemma LI_digit {c s w n : M} (h : LI c s w ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    (LI c s w) ‘ n = s ‘ (c ‘ (w ↾ n)) := by
  obtain ⟨-, m, hm⟩ := mem_LI.1 (kpair_value_mem h hn)
  obtain ⟨rfl, h'⟩ := kpair_iff.1 hm
  exact h'

lemma LII_digit {c s w n : M} (h : LII c s w ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    (LII c s w) ‘ n = s ‘ (c ‘ (w ↾ (succ n))) := by
  obtain ⟨-, m, hm⟩ := mem_LII.1 (kpair_value_mem h hn)
  obtain ⟨rfl, h'⟩ := kpair_iff.1 hm
  exact h'

/-- A set defined by a function `L` whose `n`th digit depends on finitely many digits is
reducible. -/
lemma wle_of_function {A B : M} (L : M → M) (hL : ℒₛₑₜ-function₁ L)
    (hmem : ∀ x ∈ (ω : M) ^ (ω : M), L x ∈ (ω : M) ^ (ω : M))
    (hc : ∀ p ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ (ω : M) ^ (ω : M),
      q ↾ k = p ↾ k → (L q) ‘ n = (L p) ‘ n)
    (hA : ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ L x ∈ B) : WLE A B := by
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M) ^ (ω : M)) L hL hmem
  have hv : ∀ x ∈ (ω : M) ^ (ω : M), f ‘ x = L x := fun x hx =>
    value_eq hf ((hfr _ _).2 ⟨hx, rfl⟩)
  refine wadgeLE_iff.2 ⟨f, hf, fun p hp n hn => ?_, fun x => ?_⟩
  · obtain ⟨k, hk, h⟩ := hc p hp n hn
    exact ⟨k, hk, fun q hq hqp => by rw [hv q hq, hv p hp]; exact h q hq hqp⟩
  · rw [hA]
    exact and_congr_right fun hx => by rw [hv x hx]

/-- **Wadge's lemma**, in the form given by the two players: either player I wins the game for `A`
and `B`, so that some `LI c s w` lies in `A` exactly when `w` is not in `B`, or `A` is reducible to
`B`. -/
theorem AD.wadge_game (hM : M ⊨ ZF) (hAD : AD M) {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) {A : M} (B : M)
    (hA : A ⊆ (ω : M) ^ (ω : M)) :
    (∃ s ∈ (ω : M) ^ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M), LI c s w ∈ (ω : M) ^ (ω : M) ∧
      (LI c s w ∈ A ↔ w ∉ B)) ∨ WLE A B := by
  rcases hAD.functional hM hc hci (fun x y => x ∈ A ↔ y ∉ B) (by clear * -; definability) with
    ⟨s, hs, h⟩ | ⟨t, ht, h⟩
  · exact .inl ⟨s, hs, h⟩
  · refine .inr (wle_of_function (LII c t) (by clear * -; definability) (fun x hx => (h x hx).1)
      (fun p hp n hn => ⟨succ n, ω_succ_closed hn, fun q hq hqp => ?_⟩) fun x => ?_)
    · rw [LII_digit (h q hq).1 hn, LII_digit (h p hp).1 hn, hqp]
    · constructor
      · intro hx
        have := (h x (hA x hx)).2
        exact ⟨hA x hx, by by_contra hcon; exact this (by simp [hx, hcon])⟩
      · rintro ⟨hx, hxB⟩
        have := (h x hx).2
        by_contra hcon
        exact this (by simp [hxB, hcon])

/-- If player I wins the game for `A` and `B`, the complement of `B` is reducible to `A`. -/
lemma wle_of_LI {A B c s : M} (h : ∀ w ∈ (ω : M) ^ (ω : M), LI c s w ∈ (ω : M) ^ (ω : M) ∧
    (LI c s w ∈ A ↔ w ∉ B)) : WLE (((ω : M) ^ (ω : M)) \ B) A := by
  refine wle_of_function (LI c s) (by clear * -; definability) (fun x hx => (h x hx).1)
    (fun p hp n hn => ⟨n, hn, fun q hq hqp => ?_⟩) fun x => ?_
  · rw [LI_digit (h q hq).1 hn, LI_digit (h p hp).1 hn, hqp]
  · rw [mem_sdiff_iff]
    exact and_congr_right fun hx => (h x hx).2.symm

/-- **Wadge's lemma.** Under `AD`, for all sets `A` and `B` of reals, `A` is reducible to `B` or the
complement of `B` is reducible to `A`. -/
theorem AD.wadge (hM : M ⊨ ZF) (hAD : AD M) {A : M} (B : M) (hA : A ⊆ (ω : M) ^ (ω : M)) :
    WLE A B ∨ WLE (((ω : M) ^ (ω : M)) \ B) A := by
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  rcases hAD.wadge_game hM hc hci B hA with ⟨s, -, h⟩ | h
  · exact .inr (wle_of_LI h)
  · exact .inl h

end evaluation

/-! ### Absoluteness -/

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] lemma val_LI (c s w : Inner K) : (LI c s w).val = LI c.val s.val w.val := by
  refine val_eq_of (fun p => ?_) fun p hp => ?_
  · rw [mem_LI, mem_LI, mem_iff]
    simp only [val_prod, val_ω]
    refine and_congr_right fun h => ⟨fun ⟨n, hn⟩ => ⟨n.val, by rw [hn]; simp⟩, fun ⟨n, hn⟩ => ?_⟩
    have hnK := (of_kpair (hn ▸ p.property : (⟨n, _⟩ₖ : M) ∈ K)).1
    exact ⟨⟨n, hnK⟩, val_inj.1 (by simpa using hn)⟩
  · have := (mem_LI.1 hp).1
    rw [← val_ω (K := K), ← val_prod] at this
    exact mem_of_mem_val _ this
@[simp] lemma val_LII (c s w : Inner K) : (LII c s w).val = LII c.val s.val w.val := by
  refine val_eq_of (fun p => ?_) fun p hp => ?_
  · rw [mem_LII, mem_LII, mem_iff]
    simp only [val_prod, val_ω]
    refine and_congr_right fun h => ⟨fun ⟨n, hn⟩ => ⟨n.val, by rw [hn]; simp⟩, fun ⟨n, hn⟩ => ?_⟩
    have hnK := (of_kpair (hn ▸ p.property : (⟨n, _⟩ₖ : M) ∈ K)).1
    exact ⟨⟨n, hnK⟩, val_inj.1 (by simpa using hn)⟩
  · have := (mem_LII.1 hp).1
    rw [← val_ω (K := K), ← val_prod] at this
    exact mem_of_mem_val _ this


end Inner

end ADPlus
