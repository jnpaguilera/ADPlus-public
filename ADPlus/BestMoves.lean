import ADPlus.WinningPositions

/-!
# Best moves exist

`Best Y A φ d k u`: the position `u` of length `2k + 1` is winning for player I, and `F` wins the
comparison game `H_k(u, v)` for every other winning position `v` that differs from `u` only in the
last move. `exists_best`: every winning position of length `2k` extends to a best one.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Doubling -/

/-- `d(n) = 2n` -/
structure IsDbl (d : M) : Prop where
  mem : d ∈ (ω : M) ^ (ω : M)
  zero : d ‘ 0 = 0
  succ : ∀ n ∈ (ω : M), d ‘ (succ n) = succ (succ (d ‘ n))

lemma exists_isDbl : ∃ d : M, IsDbl d := by
  obtain ⟨d, hd, h₀, hs⟩ := exists_natRec (X := (ω : M)) (fun _ z => succ (succ z))
    (by definability) zero_mem_ω fun n _ z hz => ω_succ_closed (ω_succ_closed hz)
  exact ⟨d, hd, h₀, hs⟩

namespace IsDbl

variable {d : M} (hd : IsDbl d)

include hd

lemma mem_ω {k : M} (hk : k ∈ (ω : M)) : d ‘ k ∈ (ω : M) := value_mem hd.mem hk

lemma mem_ω' {k : M} (hk : k ∈ (ω : M)) : SetTheory.succ (d ‘ k) ∈ (ω : M) :=
  ω_succ_closed (hd.mem_ω hk)

lemma even (hM : M ⊨ ZF) : ∀ k ∈ (ω : M), d ‘ k ∈ (evens : M) := by
  apply naturalNumber_induction
  · generalize (evens : M) = e; clear * -; definability
  · rw [hd.zero]; exact zero_mem_evens hM
  · intro k hk ih
    rw [hd.succ k hk, succ_mem_evens_iff hM (hd.mem_ω' hk), succ_mem_odds_iff hM (hd.mem_ω hk)]
    exact ih

lemma odd (hM : M ⊨ ZF) {k : M} (hk : k ∈ (ω : M)) : SetTheory.succ (d ‘ k) ∈ (odds : M) :=
  (succ_mem_odds_iff hM (hd.mem_ω hk)).2 (hd.even hM k hk)

lemma lt : ∀ l ∈ (ω : M), ∀ k ∈ l, SetTheory.succ (d ‘ k) ∈ d ‘ l := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro k hk; exact absurd hk not_mem_empty
  · intro l hl ih k hk
    rw [hd.succ l hl]
    rcases mem_succ_iff.1 hk with rfl | hk
    · exact mem_succ_self _
    · exact mem_succ_iff.2 (.inr (mem_succ_iff.2 (.inr (ih k hk))))

lemma self_sub : ∀ k ∈ (ω : M), k ⊆ d ‘ k := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro i hi; exact absurd hi not_mem_empty
  · intro k hk ih i hi
    rw [hd.succ k hk]
    rcases mem_succ_iff.1 hi with rfl | hi
    · have := IsOrdinal.nat hk
      have := IsOrdinal.nat (hd.mem_ω hk)
      rcases IsOrdinal.subset_iff.1 ih with h | h
      · rw [← h]; exact mem_succ_iff.2 (.inr (mem_succ_self _))
      · exact mem_succ_iff.2 (.inr (mem_succ_iff.2 (.inr h)))
    · exact mem_succ_iff.2 (.inr (mem_succ_iff.2 (.inr (ih i hi))))

lemma exists_half : ∀ m ∈ (ω : M), ∃ k ∈ (ω : M), m = d ‘ k ∨ m = SetTheory.succ (d ‘ k) := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact ⟨0, zero_mem_ω, .inl hd.zero.symm⟩
  · rintro m hm ⟨k, hk, rfl | rfl⟩
    · exact ⟨k, hk, .inr rfl⟩
    · exact ⟨_, ω_succ_closed hk, .inl (hd.succ k hk).symm⟩

lemma exists_half_even (hM : M ⊨ ZF) {m : M} (hm : m ∈ (evens : M)) : ∃ k ∈ (ω : M), m = d ‘ k := by
  obtain ⟨k, hk, h | rfl⟩ := hd.exists_half m (evens_sub hm)
  · exact ⟨k, hk, h⟩
  · exact absurd hm (not_evens_of_odds (hd.odd hM hk))

end IsDbl

/-! ### Scales -/

/-- `φ` is a scale on the set `A` of `ω`-sequences from `γ`: `φ_k(x) = φ ‘ ⟨k, x⟩` is an ordinal,
the order given by `φ_k` refines the one given by `φ_n` for `n ≤ k`, and `A` contains the limit of
every sequence of its elements along which every `φ_n` is eventually constant. -/
structure IsScale (γ A φ : M) : Prop where
  ord : ∀ k ∈ (ω : M), ∀ x ∈ A, IsOrdinal (φ ‘ ⟨k, x⟩ₖ)
  mono : ∀ k ∈ (ω : M), ∀ n ∈ (ω : M), n ⊆ k → ∀ x ∈ A, ∀ y ∈ A, φ ‘ ⟨n, y⟩ₖ ∈ φ ‘ ⟨n, x⟩ₖ →
    φ ‘ ⟨k, y⟩ₖ ∈ φ ‘ ⟨k, x⟩ₖ
  lim : ∀ X : M, ∀ x ∈ γ ^ (ω : M), (∀ k ∈ (ω : M), X ‘ k ∈ A) →
    (∀ n ∈ (ω : M), ∃ N ∈ (ω : M), ∀ k ∈ (ω : M), N ⊆ k → (X ‘ k) ↾ n = x ↾ n) →
    (∀ n ∈ (ω : M), ∃ N ∈ (ω : M), ∀ k ∈ (ω : M), N ⊆ k → φ ‘ ⟨n, X ‘ k⟩ₖ = φ ‘ ⟨n, X ‘ N⟩ₖ) → x ∈ A

/-- `u` is a best position of length `2k + 1` for player I. -/
def Best (Y A φ d k u : M) : Prop := (u ∈ Y ^ (succ (d ‘ k)) ∧ PosI Y A (succ (d ‘ k)) u) ∧
  ∀ v ∈ Y ^ (succ (d ‘ k)), v ↾ (d ‘ k) = u ↾ (d ‘ k) → PosI Y A (succ (d ‘ k)) v →
    ∃ τ ∈ Y ^ finSeq Y, WonF Y A φ k (succ (d ‘ k)) u v τ

/-! ### No infinite chain of better positions -/

open Classical in
/-- The rule for `no_chain`: `U(i)` is the initial position of the play `i`, and `Z(i)` the strategy
of player `S` in the comparison game of the plays `i` and `i + 1`. -/
noncomputable def ruleB (n U Z w i m X : M) : M :=
  if m ∈ n then (U ‘ i) ‘ m else if m ∈ (odds : M) then
    (Z ‘ i) ‘ ((mix (X ‘ (succ i)) (X ‘ i)) ↾ m) else
  if i = 0 then w ‘ ((X ‘ i) ↾ m) else (Z ‘ (⋃ˢ i)) ‘ ((mix (X ‘ i) (X ‘ (⋃ˢ i))) ↾ m)

lemma ruleB_kdefinable (n U Z w : M) :
    KFun₃ (Set.univ : Set M) (fun i m X => ruleB n U Z w i m X) := by
  have h₀ := mix_kdefinable (M := M)
  have h₁ := kelem_univ n; have h₂ := kelem_univ U; have h₃ := kelem_univ Z
  have h₄ := kelem_univ w; have h₆ := kelem_univ (odds : M)
  change KDef (Set.univ : Set M) (k := 4) fun v => v 0 = ruleB n U Z w (v 1) (v 2) (v 3)
  simp only [ruleB, eq_ite_iff]
  kdefinability

/-- There is no infinite sequence of positions `U(i)` such that player `S` wins the comparison game
of `U(i)` and `U(i + 1)` for each `i`, if player I wins after `U(0)`. -/
theorem no_chain {γ Y A φ k n U Z w : M} (hφ : IsScale γ A φ) (hk : k ∈ (ω : M))
    (hn : n ∈ (ω : M)) (hU : U ∈ (Y ^ n) ^ (ω : M)) (hZ : Z ∈ (Y ^ finSeq Y) ^ (ω : M))
    (hw : w ∈ Y ^ finSeq Y) (h₀ : WonI Y A n (U ‘ 0) w)
    (hS : ∀ i ∈ (ω : M), WonS Y A φ k n (U ‘ i) (U ‘ (succ i)) (Z ‘ i)) : False := by
  have hrow : ∀ {X}, X ∈ (Y ^ (ω : M)) ^ (ω : M) → ∀ {k}, k ∈ (ω : M) → X ‘ k ∈ Y ^ (ω : M) :=
    fun hX _ hk => value_mem hX hk
  have hpred : ∀ i ∈ (ω : M), ⋃ˢ i ∈ (ω : M) := fun i hi => by
    rcases zero_or_succ i hi with rfl | ⟨j, hj, rfl⟩
    · rw [zero_def, show ⋃ˢ (∅ : M) = ∅ by simp, ← zero_def]; exact zero_mem_ω
    · rw [sUnion_succ (IsOrdinal.nat hj)]; exact hj
  obtain ⟨X, hX, hXv⟩ := exists_plays (Y := Y) ⟨_, value_mem hw (empty_mem_finSeq _)⟩
    (fun i m X => ruleB n U Z w i m X) (KDef.definable (ruleB_kdefinable n U Z w))
    (fun i hi m hm X hX => by
      have h₁ := hrow hX hi
      have h₂ := hrow hX (ω_succ_closed hi)
      have h₃ := hrow hX (hpred i hi)
      simp only [ruleB]
      split_ifs with c
      · exact value_mem (value_mem hU hi) c
      · exact value_mem (value_mem hZ hi) (restrict_mem_finSeq (mix_mem h₂ h₁) hm)
      · exact value_mem hw (restrict_mem_finSeq h₁ hm)
      · exact value_mem (value_mem hZ (hpred i hi)) (restrict_mem_finSeq (mix_mem h₁ h₃) hm))
    (fun i hi m hm X hX X' hX' hag => by
      have hj : ∀ j ∈ (ω : M), ∀ l ∈ m, (X ‘ j) ‘ l = (X' ‘ j) ‘ l := fun j hj l hl =>
        hag j hj l (subset_omega_of_mem m hm l hl) (.inl hl)
      have h₁ := hrow hX hi
      have h₂ := hrow hX (ω_succ_closed hi)
      have h₃ := hrow hX (hpred i hi)
      have h₁' := hrow hX' hi
      have h₂' := hrow hX' (ω_succ_closed hi)
      have h₃' := hrow hX' (hpred i hi)
      simp only [ruleB]
      split_ifs with c
      · rfl
      · rw [mix_restrict_eq h₂ h₁ h₂' h₁' hm (fun l hl _ => hj _ (ω_succ_closed hi) l hl)
          fun l hl _ => hj _ hi l hl]
      · rw [restrict_eq_of_agree h₁ h₁' hm fun l hl => hj _ hi l hl]
      · rw [mix_restrict_eq h₁ h₃ h₁' h₃' hm (fun l hl _ => hj _ hi l hl)
          fun l hl _ => hj _ (hpred i hi) l hl])
  have hpos : ∀ i ∈ (ω : M), (X ‘ i) ↾ n = U ‘ i := fun i hi => by
    refine seq_ext (restrict_mem_function (hrow hX hi) hn) (value_mem hU hi) fun m hm => ?_
    rw [value_restrict (hrow hX hi) hn hm, hXv i hi m (subset_omega_of_mem n hn m hm)]
    simp [ruleB, hm]
  have hall : ∀ i ∈ (ω : M), X ‘ i ∈ A → X ‘ (succ i) ∈ A ∧
      φ ‘ ⟨k, X ‘ (succ i)⟩ₖ ∈ φ ‘ ⟨k, X ‘ i⟩ₖ := fun i hi hA => by
    have hi' := ω_succ_closed hi
    have := hS i hi _ (hrow hX hi) _ (hrow hX hi') (hpos i hi) (hpos _ hi') fun m hm hmn => by
      rcases evens_or_odds hm with he | ho
      · have ho : m ∉ (odds : M) := fun ho => not_evens_of_odds ho he
        rw [mix_even (hrow hX hi) (hrow hX hi') hm he, hXv _ hi' m hm]
        simp [ruleB, hmn, ho, succ_ne_zero, sUnion_succ (IsOrdinal.nat hi)]
      · rw [mix_odd (hrow hX hi) (hrow hX hi') hm ho, hXv _ hi m hm]
        simp [ruleB, hmn, ho]
    simp only [WinF, not_and, not_forall, not_not] at this
    obtain ⟨h₁, h₂⟩ := this hA
    exact ⟨h₁, h₂⟩
  have hA₀ : X ‘ 0 ∈ A := h₀ _ (hrow hX zero_mem_ω) (hpos _ zero_mem_ω) fun m hm hmn he => by
    have ho : m ∉ (odds : M) := fun ho => not_evens_of_odds ho he
    rw [hXv _ zero_mem_ω m hm]; simp [ruleB, hmn, ho]
  have hA : ∀ i ∈ (ω : M), X ‘ i ∈ A := by
    apply naturalNumber_induction
    · clear * -; definability
    · exact hA₀
    · exact fun i hi ih => (hall i hi ih).1
  obtain ⟨i, hi, hmin⟩ := exists_least_value (S := (ω : M)) (fun i => φ ‘ ⟨k, X ‘ i⟩ₖ)
    (by clear * -; definability) (fun i hi => hφ.ord k hk _ (hA i hi)) ⟨0, zero_mem_ω⟩
  exact hmin _ (ω_succ_closed hi) (hall i hi (hA i hi)).2

/-! ### Existence of best positions -/

theorem exists_best (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {Y : M}
    (hY : ∃ e, Enumerates e Y) {γ A φ d k t : M} (hφ : IsScale γ A φ) (hd : IsDbl d)
    (hk : k ∈ (ω : M)) (ht : t ∈ Y ^ (d ‘ k)) (hpos : PosI Y A (d ‘ k) t) :
    ∃ u, u ↾ (d ‘ k) = t ∧ Best Y A φ d k u := by
  by_contra! hcon
  have hn := hd.mem_ω hk
  have hn' := hd.mem_ω' hk
  have hP := KDef.definable (posI_kdefinable A)
  obtain ⟨C, hC⟩ := separation_exists (Y ^ (succ (d ‘ k)) : M)
    (fun u => u ↾ (d ‘ k) = t ∧ PosI Y A (succ (d ‘ k)) u) (by clear * - hP; definability)
  have hstep : ∀ u ∈ C, ∃ v ∈ C, ∃ ς ∈ Y ^ finSeq Y, WonS Y A φ k (succ (d ‘ k)) u v ς :=
    fun u hu => by
      obtain ⟨hu, hut, hup⟩ := (hC u).1 hu
      by_contra! hno
      refine hcon u hut ⟨⟨hu, hup⟩, fun v hv hvu hvp => ?_⟩
      refine (hAD.compare hM hY A φ k hn' u v).resolve_right ?_
      rintro ⟨ς, hς, h⟩
      exact hno v ((hC v).2 ⟨hv, hvu.trans hut, hvp⟩) ς hς h
  obtain ⟨u₀, hu₀, hu₀t, hu₀p⟩ := hpos.even (hd.even hM k hk) hn ht
  have hu₀C := (hC u₀).2 ⟨hu₀, hu₀t, hu₀p⟩
  obtain ⟨-, -, ς₀, hς₀, -⟩ := hstep u₀ hu₀C
  obtain ⟨E, hE⟩ := separation_exists ((C ×ˢ (Y ^ finSeq Y : M)) ×ˢ (C ×ˢ (Y ^ finSeq Y : M)))
    (fun p => ∀ x ∈ Y ^ (ω : M), ∀ y ∈ Y ^ (ω : M),
      x ↾ (succ (d ‘ k)) = kpair.π₁ (kpair.π₁ p) →
      y ↾ (succ (d ‘ k)) = kpair.π₁ (kpair.π₂ p) →
      FollowsS (succ (d ‘ k)) (kpair.π₂ (kpair.π₂ p)) x y → ¬ WinF A φ k x y) (by
        have h₁ := followsS_kdefinable (M := M)
        have h₂ := winF_kdefinable A φ
        have h₃ := kelem_univ A; have h₄ := kelem_univ φ
        have h₅ := kelem_univ Y; have h₆ := kelem_univ k; have h₇ := kelem_univ d
        clear * - h₁ h₂ h₃ h₄ h₅ h₆ h₇
        refine KDef.definable (K := Set.univ) (k := 1) ?_
        kdefinability)
  have hCr : IsRealImage C := (IsRealImage.finSeq (IsRealImage.of_enumerates hY)).mono fun u hu =>
    mem_finSeq_iff.2 ⟨_, hn', ((hC u).1 hu).1⟩
  have hYa := exists_isEnum_finSeq hY
  obtain ⟨f, hf, hfE⟩ := hDC.chain (hCr.prod (isRealImage_functions hYa hY)) E
    ⟨⟨u₀, ς₀⟩ₖ, kpair_mem_iff.2 ⟨hu₀C, hς₀⟩⟩ fun p hp => by
      obtain ⟨u, hu, ς, hς, rfl⟩ := mem_prod_iff.1 hp
      obtain ⟨v, hv, ς', hς', h⟩ := hstep u hu
      have hq : (⟨v, ς'⟩ₖ : M) ∈ C ×ˢ (Y ^ finSeq Y : M) := kpair_mem_iff.2 ⟨hv, hς'⟩
      refine ⟨_, hq, (hE _).2 ⟨kpair_mem_iff.2 ⟨hp, hq⟩, ?_⟩⟩
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact h
  have hf₁ : ∀ i ∈ (ω : M), kpair.π₁ (f ‘ i) ∈ C ∧ kpair.π₂ (f ‘ i) ∈ Y ^ finSeq Y := fun i hi => by
    obtain ⟨u, hu, ς, hς, h⟩ := mem_prod_iff.1 (value_mem hf hi); rw [h]; simpa using ⟨hu, hς⟩
  obtain ⟨U, hU, hUg⟩ := exists_graph (X := (ω : M)) (Y := (Y ^ (succ (d ‘ k)) : M))
    (fun i => kpair.π₁ (f ‘ i)) (by clear * -; definability) fun i hi =>
      ((hC _).1 (hf₁ i hi).1).1
  obtain ⟨Z, hZ, hZg⟩ := exists_graph (X := (ω : M)) (Y := (Y ^ finSeq Y : M))
    (fun i => kpair.π₂ (f ‘ (succ i))) (by clear * -; definability) fun i hi =>
      (hf₁ _ (ω_succ_closed hi)).2
  have hUv : ∀ i ∈ (ω : M), U ‘ i = kpair.π₁ (f ‘ i) := fun i hi =>
    value_eq hU ((hUg _ _).2 ⟨hi, rfl⟩)
  have hZv : ∀ i ∈ (ω : M), Z ‘ i = kpair.π₂ (f ‘ (succ i)) := fun i hi =>
    value_eq hZ ((hZg _ _).2 ⟨hi, rfl⟩)
  obtain ⟨-, -, w, hw, hwin⟩ := (hC _).1 (hf₁ 0 zero_mem_ω).1
  refine no_chain hφ hk hn' hU hZ hw (hUv 0 zero_mem_ω ▸ hwin) fun i hi => ?_
  have := ((hE _).1 (hfE i hi)).2
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at this
  rw [hUv i hi, hUv _ (ω_succ_closed hi), hZv i hi]
  exact this

end ADPlus
