import ADPlus.WellfoundedRecursion

/-!
# Simultaneous recursion for infinitely many plays

`exists_plays`: a sequence of plays `x_k` (`k < ω`) can be defined simultaneously by a rule that
computes the move `x_k(m)` from all moves at earlier stages and, at the same stage `m`, from
`x_{k-1}(m)` if `m` is even and from `x_{k+1}(m)` if `m` is odd and `k < m`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A nonempty set of natural numbers below `n` has a greatest element. -/
lemma exists_greatest {S n : M} (hn : n ∈ (ω : M)) (hS : S ⊆ n) (hne : ∃ k, k ∈ S) :
    ∃ k ∈ S, ∀ l ∈ S, k ∉ l := by
  obtain ⟨b, ⟨hb, hub, hmin⟩, -⟩ := exists_least_ordinal (fun b => b ∈ (ω : M) ∧ ∀ l ∈ S, l ∈ b)
    (by clear * -; definability) ⟨n, IsOrdinal.nat hn, hn, hS⟩
  rcases zero_or_succ b hub.1 with rfl | ⟨j, hj, rfl⟩
  · obtain ⟨k, hk⟩ := hne; exact absurd (hub.2 k hk) not_mem_empty
  · have hle : ∀ l ∈ S, l = j ∨ l ∈ j := fun l hl => mem_succ_iff.1 (hub.2 l hl)
    have hjS : j ∈ S := by
      by_contra hcon
      exact hmin j (mem_succ_self j) ⟨hj, fun l hl =>
        (hle l hl).resolve_left fun h => hcon (h ▸ hl)⟩
    refine ⟨j, hjS, fun l hl hjl => ?_⟩
    have := IsOrdinal.nat hj
    rcases hle l hl with rfl | h
    · exact mem_irrefl _ hjl
    · exact mem_irrefl _ (IsOrdinal.toIsTransitive.transitive _ h _ hjl)

/-- The order of play: the move of the play `k` at stage `m` may depend on this move. -/
def Dep (k' m' k m : M) : Prop := m' ∈ m ∨ (m' = m ∧
  ((m ∈ (evens : M) ∧ k = succ k') ∨ (m ∈ (odds : M) ∧ k ∈ m ∧ k' = succ k)))

lemma exists_depRel : ∃ E : M, WellFoundedOn ((ω : M) ×ˢ (ω : M)) E ∧
    ∀ k' ∈ (ω : M), ∀ m' ∈ (ω : M), ∀ k ∈ (ω : M), ∀ m ∈ (ω : M),
      ⟨⟨k', m'⟩ₖ, ⟨k, m⟩ₖ⟩ₖ ∈ E ↔ Dep k' m' k m := by
  have hd : ℒₛₑₜ-relation₄ (Dep : M → M → M → M → Prop) := by
    unfold Dep; generalize (evens : M) = e; generalize (odds : M) = o; definability
  obtain ⟨E, hE⟩ := separation_exists (((ω : M) ×ˢ (ω : M)) ×ˢ ((ω : M) ×ˢ (ω : M)))
    (fun p => Dep (kpair.π₁ (kpair.π₁ p)) (kpair.π₂ (kpair.π₁ p)) (kpair.π₁ (kpair.π₂ p))
      (kpair.π₂ (kpair.π₂ p))) (by definability)
  have hE' : ∀ k' ∈ (ω : M), ∀ m' ∈ (ω : M), ∀ k ∈ (ω : M), ∀ m ∈ (ω : M),
      ⟨⟨k', m'⟩ₖ, ⟨k, m⟩ₖ⟩ₖ ∈ E ↔ Dep k' m' k m := fun k' hk' m' hm' k hk m hm => by
    rw [hE]; simp [hk', hm', hk, hm]
  refine ⟨E, fun S hS hne => ?_, hE'⟩
  have hSω : ∀ p ∈ S, ∃ k ∈ (ω : M), ∃ m ∈ (ω : M), p = ⟨k, m⟩ₖ := fun p hp =>
    mem_prod_iff.1 (hS p hp)
  have ho₂ : ∀ p ∈ S, IsOrdinal (kpair.π₂ p) := fun p hp => by
    obtain ⟨k, -, m, hm, rfl⟩ := hSω p hp; simpa using IsOrdinal.nat hm
  obtain ⟨q, hq, hqm⟩ := exists_least_value (S := S) (fun p => kpair.π₂ p) (by definability) ho₂ hne
  obtain ⟨k₀, hk₀, m, hm, rfl⟩ := hSω q hq
  simp only [kpair.π₂_kpair] at hqm
  obtain ⟨T, hT⟩ := separation_exists (ω : M) (fun k => ⟨k, m⟩ₖ ∈ S) (by clear * -; definability)
  -- it is enough to find `k` that has no predecessor at the same stage
  suffices h : ∃ k ∈ T, ∀ k' ∈ T, ¬ ((m ∈ (evens : M) ∧ k = succ k') ∨
      (m ∈ (odds : M) ∧ k ∈ m ∧ k' = succ k)) by
    obtain ⟨k, hk, h⟩ := h
    obtain ⟨hkω, hkS⟩ := (hT k).1 hk
    refine ⟨_, hkS, fun y hy hyE => ?_⟩
    obtain ⟨k', hk', m', hm', rfl⟩ := hSω y hy
    rcases (hE' _ hk' _ hm' _ hkω _ hm).1 hyE with h' | ⟨rfl, h'⟩
    · exact hqm _ hy (by simpa using h')
    · exact h k' ((hT k').2 ⟨hk', hy⟩) h'
  have hTne : ∃ k, k ∈ T := ⟨k₀, (hT _).2 ⟨hk₀, hq⟩⟩
  have hTo : ∀ k ∈ T, IsOrdinal k := fun k hk => IsOrdinal.nat ((hT k).1 hk).1
  by_cases hev : m ∈ (evens : M)
  · obtain ⟨k, hk, hmin⟩ := exists_least_value (S := T) (fun k => k) (by definability) hTo hTne
    refine ⟨k, hk, fun k' hk' h => ?_⟩
    rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact hmin k' hk' (mem_succ_self k')
    · exact (mem_odds_iff.1 h).2 (mem_evens_iff.1 hev)
  · by_cases hall : ∀ k ∈ T, k ∈ m
    · obtain ⟨k, hk, hmax⟩ := exists_greatest hm hall hTne
      refine ⟨k, hk, fun k' hk' h => ?_⟩
      rcases h with ⟨h, -⟩ | ⟨-, -, rfl⟩
      · exact hev h
      · exact hmax _ hk' (mem_succ_self k)
    · push Not at hall
      obtain ⟨k, hk, hkm⟩ := hall
      refine ⟨k, hk, fun k' hk' h => ?_⟩
      rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
      exacts [hev h, hkm h]

/-- The sequence of functions `k ↦ (m ↦ f(k, m))`. -/
lemma exists_curry (Y : M) : ∃ C : M → M, (ℒₛₑₜ-function₁ C) ∧
    ∀ f ∈ Y ^ ((ω : M) ×ˢ (ω : M)), C f ∈ (Y ^ (ω : M)) ^ (ω : M) ∧
      ∀ k ∈ (ω : M), ∀ m ∈ (ω : M), ((C f) ‘ k) ‘ m = f ‘ ⟨k, m⟩ₖ := by
  have hex : ∀ f : M, ∃ z : M, ∀ p, p ∈ z ↔ p ∈ (ω : M) ×ˢ (Y ^ (ω : M) : M) ∧
      ∀ m ∈ (ω : M), (kpair.π₂ p) ‘ m = f ‘ ⟨kpair.π₁ p, m⟩ₖ := fun f =>
    separation_exists _ _ (by clear * -; definability)
  choose C hC using hex
  have hCd : ℒₛₑₜ-function₁ C := by
    have : ℒₛₑₜ-relation (fun z f : M => ∀ p, p ∈ z ↔ p ∈ (ω : M) ×ˢ (Y ^ (ω : M) : M) ∧
      ∀ m ∈ (ω : M), (kpair.π₂ p) ‘ m = f ‘ ⟨kpair.π₁ p, m⟩ₖ) := by clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hC]
    exact Iff.rfl
  refine ⟨C, hCd, fun f hf => ?_⟩
  have key : ∀ k ∈ (ω : M), ∃ z ∈ Y ^ (ω : M), ⟨k, z⟩ₖ ∈ C f ∧ ∀ m ∈ (ω : M), z ‘ m = f ‘ ⟨k, m⟩ₖ :=
    fun k hk => by
      obtain ⟨z, hz, hzg⟩ := exists_graph (X := (ω : M)) (Y := Y) (fun m => f ‘ ⟨k, m⟩ₖ)
        (by clear * -; definability) fun m hm => value_mem hf (kpair_mem_iff.2 ⟨hk, hm⟩)
      have hzv : ∀ m ∈ (ω : M), z ‘ m = f ‘ ⟨k, m⟩ₖ := fun m hm =>
        value_eq hz ((hzg _ _).2 ⟨hm, rfl⟩)
      exact ⟨z, hz, (hC _ _).2 ⟨kpair_mem_iff.2 ⟨hk, hz⟩, by simpa using hzv⟩, hzv⟩
  have hCf : C f ∈ (Y ^ (ω : M)) ^ (ω : M) := by
    refine mem_function.intro (fun p hp => ((hC f p).1 hp).1) fun k hk => ?_
    obtain ⟨z, hz, hzC, hzv⟩ := key k hk
    refine ⟨z, hzC, fun z' hz' => ?_⟩
    obtain ⟨h₁, h₂⟩ := (hC _ _).1 hz'
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h₂
    exact play_ext (kpair_mem_iff.1 h₁).2 hz fun m hm => by rw [h₂ m hm, hzv m hm]
  refine ⟨hCf, fun k hk m hm => ?_⟩
  obtain ⟨z, hz, hzC, hzv⟩ := key k hk
  rw [value_eq hCf hzC, hzv m hm]

/-- **Simultaneous recursion**: infinitely many plays `x_k = X(k)` are defined at once by a rule
`x_k(m) = G(k, m, X)` that depends only on the earlier moves of all plays in the order `Dep`. -/
theorem exists_plays {Y : M} (hY : ∃ y, y ∈ Y) (G : M → M → M → M) (hG : ℒₛₑₜ-function₃ G)
    (hGY : ∀ k ∈ (ω : M), ∀ m ∈ (ω : M), ∀ X ∈ (Y ^ (ω : M)) ^ (ω : M), G k m X ∈ Y)
    (hdep : ∀ k ∈ (ω : M), ∀ m ∈ (ω : M), ∀ X ∈ (Y ^ (ω : M)) ^ (ω : M),
      ∀ X' ∈ (Y ^ (ω : M)) ^ (ω : M),
      (∀ k' ∈ (ω : M), ∀ m' ∈ (ω : M), Dep k' m' k m → (X ‘ k') ‘ m' = (X' ‘ k') ‘ m') →
        G k m X = G k m X') :
    ∃ X ∈ (Y ^ (ω : M)) ^ (ω : M), ∀ k ∈ (ω : M), ∀ m ∈ (ω : M), (X ‘ k) ‘ m = G k m X := by
  obtain ⟨E, hwf, hE⟩ := exists_depRel (M := M)
  obtain ⟨C, hCd, hC⟩ := exists_curry Y
  obtain ⟨f, hf, hfv⟩ := exists_wfRec hY hwf (fun p f => G (kpair.π₁ p) (kpair.π₂ p) (C f))
    (by clear * - hG hCd; definability) (fun p hp f hf => by
      obtain ⟨k, hk, m, hm, rfl⟩ := mem_prod_iff.1 hp
      simpa using hGY k hk m hm _ (hC f hf).1)
    fun p hp f hf g hg h => by
      obtain ⟨k, hk, m, hm, rfl⟩ := mem_prod_iff.1 hp
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      refine hdep k hk m hm _ (hC f hf).1 _ (hC g hg).1 (fun k' hk' m' hm' h' => ?_)
      rw [(hC f hf).2 k' hk' m' hm', (hC g hg).2 k' hk' m' hm']
      exact h _ (kpair_mem_iff.2 ⟨hk', hm'⟩) ((hE _ hk' _ hm' _ hk _ hm).2 h')
  refine ⟨C f, (hC f hf).1, fun k hk m hm => ?_⟩
  rw [(hC f hf).2 k hk m hm, hfv _ (kpair_mem_iff.2 ⟨hk, hm⟩), kpair.π₁_kpair, kpair.π₂_kpair]

end ADPlus
