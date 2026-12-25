import ADPlus.Plays

/-!
# `AD_ℝ` implies `AD`

Section 1 of the manuscript, which states the implication without proof. Everything takes place in
an arbitrary model `M` of ZF, which may be ill-founded and have a nonstandard `ω`.

A natural number `n` is coded by the real with constant value `n`, and a real `x` is read as the
natural number `x(0)`. A game on `ω` becomes a game on `ℝ` in which every move is read in this way.
A winning strategy `σ` in the game on `ℝ` may play reals that are not codes, so the strategy `τ` for
the game on `ω` cannot simply apply `σ` to coded positions. Instead, `τ` reconstructs from a
position in the game on `ω` the position in the game on `ℝ` that arises when `σ` is followed and the
opponent plays codes. This position is unique, so no choice principle is used in `M`.
-/

universe u

namespace ADPlus

/-- **`AD`**: every game of length `ω` with moves in `ω` is determined. This is `ADReal` with `ω` in
place of the set of reals. -/
def AD (M : Type u) [setLang.Structure M] : Prop :=
  ∀ w : M, IsOmega w → ∀ A, (∀ p, p ε A → IsPlay p w) → Determined w A

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

section transfer

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Initial segments of plays -/

lemma restrict_mem_function {X q n : M} (hq : q ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) :
    q ↾ n ∈ X ^ n := by
  have hnω := subset_omega_of_mem n hn
  refine mem_function.intro (fun z hz => ?_) fun k hk => ?_
  · obtain ⟨hzq, k, hk, y, rfl⟩ := mem_restrict_iff.1 hz
    exact kpair_mem_iff.2 ⟨hk, (mem_of_mem_functions hq hzq).2⟩
  · exact ⟨q ‘ k, kpair_mem_restrict_iff.2 ⟨kpair_value_mem hq (hnω k hk), hk⟩, fun y hy =>
      (value_eq hq (kpair_mem_restrict_iff.1 hy).1).symm⟩

lemma restrict_mem_finSeq {X q n : M} (hq : q ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) :
    q ↾ n ∈ finSeq X := mem_finSeq_iff.2 ⟨n, hn, restrict_mem_function hq hn⟩

lemma domain_restrict_of_play {X q n : M} (hq : q ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) :
    domain (q ↾ n) = n := by
  rw [domain_restrict_eq, domain_eq_of_mem_function hq,
    inter_eq_right_of_subset (subset_omega_of_mem n hn)]

lemma value_restrict {X q n k : M} (hq : q ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) (hk : k ∈ n) :
    (q ↾ n) ‘ k = q ‘ k :=
  value_eq (restrict_mem_function hq hn)
    (kpair_mem_restrict_iff.2 ⟨kpair_value_mem hq (subset_omega_of_mem n hn k hk), hk⟩)

/-- Two plays with the same moves are equal. -/
lemma play_ext {Y p p' : M} (hp : p ∈ Y ^ (ω : M)) (hp' : p' ∈ Y ^ (ω : M))
    (h : ∀ n ∈ (ω : M), p ‘ n = p' ‘ n) : p = p' :=
  function_ext hp hp' fun n hn y _ hy => by
    rw [← value_eq hp hy, h n hn]
    exact kpair_value_mem hp' hn

lemma kpair_mem_of_followsAt {Y τ p n : M} (hp : p ∈ Y ^ (ω : M)) (h : FollowsAt τ p n) :
    ⟨p ↾ n, p ‘ n⟩ₖ ∈ τ := by
  obtain ⟨y, hy, hyp⟩ := followsAt_iff.1 h
  rwa [value_eq hp hyp]

/-! ### Transferring a strategy -/

/-- Before stage `n`, the play `q` follows `σ` at the stages in `T`, and at the other stages `k` its
move is the code `c(u(k))` of `u(k)`. -/
def Shadows (T σ c u q n : M) : Prop :=
  ∀ k ∈ n, (k ∈ T → q ‘ k = σ ‘ (q ↾ k)) ∧ (k ∉ T → q ‘ k = c ‘ (u ‘ k))

lemma exists_shadow {X Y T σ c u D : M} (hσ : σ ∈ X ^ finSeq X) (hc : c ∈ X ^ Y)
    (hD : D ⊆ (ω : M)) (hu : ∀ k ∈ D, u ‘ k ∈ Y) :
    ∃ q ∈ X ^ (ω : M), Shadows T σ c u q D := by
  classical
  let r : M → M := fun t =>
    if domain t ∈ D ∧ domain t ∉ T then c ‘ (u ‘ (domain t)) else σ ‘ t
  have hr : ℒₛₑₜ-function₁ r := by
    change ℒₛₑₜ-relation (fun y t : M => y = r t)
    simp only [r, eq_ite_iff]
    definability
  have hmem : ∀ t ∈ finSeq X, r t ∈ X := fun t ht => by
    by_cases h : domain t ∈ D ∧ domain t ∉ T
    · simp only [r, ite_eq_left h]; exact value_mem hc (hu _ h.1)
    · simp only [r, ite_eq_right h]; exact value_mem hσ ht
  obtain ⟨G, hG, hGr⟩ := exists_graph r hr hmem
  obtain ⟨q, hq, hqG⟩ := exists_play_following hG
  refine ⟨q, hq, fun k hk => ?_⟩
  obtain ⟨hfin, hval⟩ := hqG k (hD k hk)
  have hdom : domain (q ↾ k) = k := domain_restrict_of_play hq (hD k hk)
  rw [value_eq hG ((hGr _ _).2 ⟨hfin, rfl⟩)] at hval
  constructor
  · intro hT; simpa [r, hdom, hT] using hval
  · intro hT; simpa [r, hdom, hT, hk] using hval

lemma restrict_succ_eq {X q n : M} (hq : q ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) :
    q ↾ (succ n) = insert ⟨n, q ‘ n⟩ₖ (q ↾ n) := by
  ext z
  simp only [mem_restrict_iff, mem_insert, mem_succ_iff]
  constructor
  · rintro ⟨hz, k, rfl | hk, y, rfl⟩
    · left; rw [value_eq hq hz]
    · exact .inr ⟨hz, k, hk, y, rfl⟩
  · rintro (rfl | ⟨hz, k, hk, y, rfl⟩)
    · exact ⟨kpair_value_mem hq hn, n, .inl rfl, _, rfl⟩
    · exact ⟨hz, k, .inr hk, y, rfl⟩

/-- The position reached before stage `n` depends only on the first `n` moves of `u`. -/
lemma Shadows.restrict_eq {X T σ c u v q q' n : M} (hq : q ∈ X ^ (ω : M))
    (hq' : q' ∈ X ^ (ω : M)) (hn : n ∈ (ω : M)) (h : Shadows T σ c u q n)
    (h' : Shadows T σ c v q' n) (huv : ∀ k ∈ n, u ‘ k = v ‘ k) : q ↾ n = q' ↾ n := by
  have key : ∀ m ∈ (ω : M), m ⊆ n → q ↾ m = q' ↾ m := by
    apply naturalNumber_induction
    · definability
    · intro _; simp [zero_def]
    · intro m hm ih hmn
      have hmn' : m ∈ n := hmn m (by simp)
      have ih' := ih fun k hk => hmn k (mem_succ_iff.2 (.inr hk))
      have : q ‘ m = q' ‘ m := by
        by_cases hT : m ∈ T
        · rw [(h m hmn').1 hT, (h' m hmn').1 hT, ih']
        · rw [(h m hmn').2 hT, (h' m hmn').2 hT, huv m hmn']
      rw [restrict_succ_eq hq hm, restrict_succ_eq hq' hm, ih', this]
  exact key n hn (subset_refl n)

/-- **Transfer of a strategy.** Let `d : X → Y` have a right inverse `c : Y → X` in `M`, and let `σ`
be a strategy for games on `X`. There is a strategy `τ` for games on `Y` such that every play `p` on
`Y` that follows `τ` at the stages in `T` has the form `d ∘ q` for some play `q` on `X` that follows
`σ` at the stages in `T`. -/
theorem exists_transfer {X Y d c σ : M} (T : M) (hd : d ∈ Y ^ X) (hc : c ∈ X ^ Y)
    (hdc : ∀ y ∈ Y, d ‘ (c ‘ y) = y) (hσ : σ ∈ X ^ finSeq X) :
    ∃ τ ∈ Y ^ finSeq Y, ∀ p ∈ Y ^ (ω : M), (∀ n ∈ (ω : M), n ∈ T → ⟨p ↾ n, p ‘ n⟩ₖ ∈ τ) →
      ∃ q ∈ X ^ (ω : M), (∀ n ∈ (ω : M), n ∈ T → ⟨q ↾ n, q ‘ n⟩ₖ ∈ σ) ∧
        ∀ n ∈ (ω : M), p ‘ n = d ‘ (q ‘ n) := by
  have hdom : ∀ s ∈ finSeq Y, domain s ∈ (ω : M) ∧ s ∈ Y ^ domain s := fun s hs => by
    obtain ⟨n, hn, hsn⟩ := mem_finSeq_iff.1 hs
    rw [domain_eq_of_mem_function hsn]
    exact ⟨hn, hsn⟩
  let τ : M := {z ∈ finSeq Y ×ˢ Y ; ∃ s q, q ∈ X ^ (ω : M) ∧ Shadows T σ c s q (domain s) ∧
    z = ⟨s, d ‘ (σ ‘ (q ↾ (domain s)))⟩ₖ}
  have hτiff : ∀ s y, ⟨s, y⟩ₖ ∈ τ ↔ (s ∈ finSeq Y ∧ y ∈ Y) ∧ ∃ q ∈ X ^ (ω : M),
      Shadows T σ c s q (domain s) ∧ y = d ‘ (σ ‘ (q ↾ (domain s))) := by
    intro s y
    simp only [τ, mem_sep_iff, kpair_mem_iff, kpair_iff]
    refine and_congr_right' ⟨?_, fun ⟨q, hq, hsh, hy⟩ => ⟨s, q, hq, hsh, rfl, hy⟩⟩
    rintro ⟨s', q, hq, hsh, rfl, hy⟩
    exact ⟨q, hq, hsh, hy⟩
  have hτ : τ ∈ Y ^ finSeq Y := by
    refine mem_function.intro (by simp [τ]) fun s hs => ?_
    obtain ⟨hn, hsn⟩ := hdom s hs
    obtain ⟨q, hq, hsh⟩ := exists_shadow (T := T) hσ hc (subset_omega_of_mem _ hn)
      (fun k hk => value_mem hsn hk)
    refine ⟨d ‘ (σ ‘ (q ↾ (domain s))), (hτiff _ _).2
      ⟨⟨hs, value_mem hd (value_mem hσ (restrict_mem_finSeq hq hn))⟩, q, hq, hsh, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨-, q', hq', hsh', rfl⟩ := (hτiff _ _).1 hy
    rw [hsh.restrict_eq hq hq' hn hsh' fun _ _ => rfl]
  refine ⟨τ, hτ, fun p hp hfol => ?_⟩
  obtain ⟨q, hq, hsh⟩ := exists_shadow (T := T) hσ hc (subset_refl (ω : M))
    (fun k hk => value_mem hp hk)
  refine ⟨q, hq, fun n hn hT => ?_, fun n hn => ?_⟩
  · rw [(hsh n hn).1 hT]
    exact kpair_value_mem hσ (restrict_mem_finSeq hq hn)
  · by_cases hT : n ∈ T
    · -- `τ` reconstructed the position `q ↾ n`
      obtain ⟨-, q', hq', hsh', hval⟩ := (hτiff _ _).1 (hfol n hn hT)
      rw [domain_restrict_of_play hp hn] at hsh' hval
      have hagree : q ↾ n = q' ↾ n := by
        refine Shadows.restrict_eq hq hq' hn (fun k hk => hsh k (subset_omega_of_mem n hn k hk))
          hsh' fun k hk => ?_
        exact (value_restrict hp hn hk).symm
      rw [hval, ← hagree, (hsh n hn).1 hT]
    · rw [(hsh n hn).2 hT, hdc _ (value_mem hp hn)]

/-! ### Transferring determinacy -/

lemma isEvenNat_iff_mem {n : M} : IsEvenNat n ↔ n ∈ (ω : M) ∧ ∃ e : M, ∅ ∈ e ∧ n ∈ e ∧
    ∀ k ∈ n, (succ k ∈ e ↔ k ∉ e) := by
  simp only [IsEvenNat, isOmega_iff, isEmp_iff, isSucc_iff, mem_iff_mem]
  constructor
  · rintro ⟨_, e, _, rfl, hn, rfl, hz, hne, h⟩
    exact ⟨hn, e, hz, hne, fun k hk => h k _ hk rfl⟩
  · rintro ⟨hn, e, hz, hne, h⟩
    exact ⟨ω, e, ∅, rfl, hn, rfl, hz, hne, fun k _ hk hs => hs ▸ h k hk⟩

/-- The set of even natural numbers. -/
noncomputable def evens : M :=
  {n ∈ (ω : M) ; ∃ e : M, ∅ ∈ e ∧ n ∈ e ∧ ∀ k ∈ n, (succ k ∈ e ↔ k ∉ e)}

lemma mem_evens_iff {n : M} : n ∈ (evens : M) ↔ IsEvenNat n := by
  rw [evens, mem_sep_iff, isEvenNat_iff_mem]

/-- The set of odd natural numbers. -/
noncomputable def odds : M := {n ∈ (ω : M) ; n ∉ (evens : M)}

lemma mem_odds_iff {n : M} : n ∈ (odds : M) ↔ n ∈ (ω : M) ∧ ¬ IsEvenNat n := by
  rw [odds, mem_sep_iff, mem_evens_iff]

/-- The payoff set of the game on `X` that is decoded by `d` into the game with payoff `A` on `Y`:
the plays `q` such that `d ∘ q` belongs to `A`. -/
noncomputable def pullbackPayoff (X Y d A : M) : M :=
  {q ∈ X ^ (ω : M) ; ∃ p ∈ A, p ∈ Y ^ (ω : M) ∧ ∀ n ∈ (ω : M), p ‘ n = d ‘ (q ‘ n)}

lemma mem_pullbackPayoff_iff {X Y d A p q : M} (hp : p ∈ Y ^ (ω : M)) (hq : q ∈ X ^ (ω : M))
    (h : ∀ n ∈ (ω : M), p ‘ n = d ‘ (q ‘ n)) : q ∈ pullbackPayoff X Y d A ↔ p ∈ A := by
  rw [pullbackPayoff, mem_sep_iff]
  constructor
  · rintro ⟨-, p', hp'A, hp', h'⟩
    have : p = p' := play_ext hp hp' fun n hn => by rw [h n hn, h' n hn]
    exact this ▸ hp'A
  · intro hpA
    exact ⟨hq, p, hpA, hp, h⟩

/-- If `X` maps onto `Y` by a function with a right inverse in `M`, and all games on `X` are
determined, then all games on `Y` are determined. -/
theorem determined_of_rightInverse {X Y d c : M} (hd : d ∈ Y ^ X) (hc : c ∈ X ^ Y)
    (hdc : ∀ y ∈ Y, d ‘ (c ‘ y) = y)
    (h : ∀ B : M, (∀ q, q ε B → IsPlay q X) → Determined X B) (A : M) : Determined Y A := by
  have hB : ∀ q, q ε pullbackPayoff X Y d A → IsPlay q X := fun q hq => by
    rw [mem_iff_mem, pullbackPayoff, mem_sep_iff] at hq
    exact isPlay_iff.2 hq.1
  rcases h _ hB with ⟨σ, hσ, hwin⟩ | ⟨σ, hσ, hwin⟩
  · obtain ⟨τ, hτ, htr⟩ := exists_transfer evens hd hc hdc (isStrategy_iff.1 hσ)
    refine .inl ⟨τ, isStrategy_iff.2 hτ, fun p hp hfol => ?_⟩
    have hp' := isPlay_iff.1 hp
    obtain ⟨q, hq, hqσ, hpq⟩ := htr p hp' fun n hn hT =>
      kpair_mem_of_followsAt hp' (hfol ω n (isOmega_iff.2 rfl) hn (mem_evens_iff.1 hT))
    refine (mem_pullbackPayoff_iff hp' hq hpq).1 (hwin q (isPlay_iff.2 hq) fun w n hw hn hev => ?_)
    obtain rfl := isOmega_iff.1 hw
    exact followsAt_iff.2 ⟨q ‘ n, hqσ n hn (mem_evens_iff.2 hev), kpair_value_mem hq hn⟩
  · obtain ⟨τ, hτ, htr⟩ := exists_transfer odds hd hc hdc (isStrategy_iff.1 hσ)
    refine .inr ⟨τ, isStrategy_iff.2 hτ, fun p hp hfol hpA => ?_⟩
    have hp' := isPlay_iff.1 hp
    obtain ⟨q, hq, hqσ, hpq⟩ := htr p hp' fun n hn hT =>
      kpair_mem_of_followsAt hp' (hfol ω n (isOmega_iff.2 rfl) hn (mem_odds_iff.1 hT).2)
    refine hwin q (isPlay_iff.2 hq) (fun w n hw hn hodd => ?_)
      ((mem_pullbackPayoff_iff hp' hq hpq).2 hpA)
    obtain rfl := isOmega_iff.1 hw
    exact followsAt_iff.2 ⟨q ‘ n, hqσ n hn (mem_odds_iff.2 ⟨hn, hodd⟩), kpair_value_mem hq hn⟩

/-! ### Coding natural numbers by reals -/

/-- There are functions `d : ω^ω → ω` and `c : ω → ω^ω` in `M` with `d(c(n)) = n`: let `d(x) = x(0)`
and let `c(n)` be the constant function with value `n`. -/
lemma exists_coding : ∃ d ∈ (ω : M) ^ ((ω : M) ^ (ω : M)), ∃ c ∈ ((ω : M) ^ (ω : M)) ^ (ω : M),
    ∀ n ∈ (ω : M), d ‘ (c ‘ n) = n := by
  have hconst : ∀ n ∈ (ω : M), (ω : M) ×ˢ ({n} : M) ∈ (ω : M) ^ (ω : M) := fun n hn =>
    mem_function.intro (prod_subset_prod_of_subset (subset_refl _) (by simpa using hn))
      fun k hk => ⟨n, by simp [hk], fun m hm => by simpa [hk] using hm⟩
  obtain ⟨d, hd, hdr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M)) (fun x => x ‘ 0)
    (by definability) fun x hx => value_mem hx zero_mem_ω
  obtain ⟨c, hc, hcr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun n => (ω : M) ×ˢ ({n} : M)) (by definability) hconst
  refine ⟨d, hd, c, hc, fun n hn => ?_⟩
  rw [value_eq hc ((hcr _ _).2 ⟨hn, rfl⟩), value_eq hd ((hdr _ _).2 ⟨hconst n hn, rfl⟩)]
  exact value_eq (hconst n hn) (by simp)

end transfer

/-! ### The theorem -/

/-- **`AD_ℝ` implies `AD`**, in every model of ZF. -/
theorem ADReal.ad (hM : M ⊨ ZF) (h : ADReal M) : AD M := by
  intro w hw A _
  have : Nonempty M := ⟨w⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isOmega_iff.1 hw
  obtain ⟨d, hd, c, hc, hdc⟩ := exists_coding (M := M)
  exact determined_of_rightInverse hd hc hdc (h _ (isReals_iff.2 rfl)) A

end ADPlus
