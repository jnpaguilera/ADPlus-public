import ADPlus.BestStrategy

/-!
# Scales from Suslin representations

If `B` is the projection of a tree `T` on `ω × κ` and `h : γ^ω → ω^ω` is continuous, then the set
`A = h⁻¹(B)` has a scale: `φ_k(x)` is the rank of the first `k + 1` terms of the leftmost witness
for `h(x) ∈ B` in the lexicographic order.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Finitely many properties that hold for all large numbers hold together for all large numbers. -/
lemma eventually_forall (P : M → M → Prop) (hP : ℒₛₑₜ-relation P)
    (h : ∀ i ∈ (ω : M), ∃ N ∈ (ω : M), ∀ k ∈ (ω : M), N ⊆ k → P i k) :
    ∀ n ∈ (ω : M), ∃ N ∈ (ω : M), ∀ k ∈ (ω : M), N ⊆ k → ∀ i ∈ n, P i k := by
  apply naturalNumber_induction
  · clear * - hP; definability
  · exact ⟨0, zero_mem_ω, fun k _ _ i hi => absurd hi not_mem_empty⟩
  · rintro n hn ⟨N, hN, h₁⟩
    obtain ⟨N', hN', h₂⟩ := h n hn
    obtain ⟨m, hm, hNm, hN'm⟩ := exists_nat_max hN hN'
    refine ⟨m, hm, fun k hk hmk i hi => ?_⟩
    rcases mem_succ_iff.1 hi with rfl | hi
    · exact h₂ k hk (subset_trans hN'm hmk)
    · exact h₁ k hk (subset_trans hNm hmk) i hi

/-- `f` is a witness for `r ∈ p[T]`. -/
def Wit (κ T r f : M) : Prop := f ∈ κ ^ (ω : M) ∧ ∀ n ∈ (ω : M), ⟨r ↾ n, f ↾ n⟩ₖ ∈ T

/-- `f` is the leftmost witness for `r ∈ p[T]`. -/
def LeftWit (κ T r f : M) : Prop := Wit κ T r f ∧
  ∀ n ∈ (ω : M), ∀ g, Wit κ T r g → g ↾ n = f ↾ n → g ‘ n ∉ f ‘ n

lemma wit_definable (κ T : M) : ℒₛₑₜ-relation (Wit κ T) := by unfold Wit; definability

lemma leftWit_definable (κ T : M) : ℒₛₑₜ-relation (LeftWit κ T) := by
  have := wit_definable κ T
  unfold LeftWit; definability

lemma LeftWit.unique {κ T r f g : M} (hκ : IsOrdinal κ) (hf : LeftWit κ T r f)
    (hg : LeftWit κ T r g) : f = g := by
  have key : ∀ n ∈ (ω : M), f ↾ n = g ↾ n := by
    apply naturalNumber_induction
    · clear * -; definability
    · simp [zero_def]
    · intro n hn ih
      have h₁ := hf.2 n hn g hg.1 ih.symm
      have h₂ := hg.2 n hn f hf.1 ih
      have := IsOrdinal.of_mem (value_mem hf.1.1 hn)
      have := IsOrdinal.of_mem (value_mem hg.1.1 hn)
      have : f ‘ n = g ‘ n := by
        rcases IsOrdinal.mem_trichotomy (α := f ‘ n) (β := g ‘ n) with h | h | h
        exacts [absurd h h₂, h, absurd h h₁]
      rw [restrict_succ_eq hf.1.1 hn, restrict_succ_eq hg.1.1 hn, ih, this]
  exact play_ext hf.1.1 hg.1.1 fun n hn => agree_of_restrict_eq hf.1.1 hg.1.1 (ω_succ_closed hn)
    (key _ (ω_succ_closed hn)) (mem_succ_self n)

/-- If there is a witness, there is a leftmost one. -/
lemma exists_leftWit {κ T r f₀ : M} (hκ : IsOrdinal κ) (h₀ : Wit κ T r f₀) :
    ∃ f, LeftWit κ T r f := by
  have hW := wit_definable κ T
  let Q : M → M → Prop := fun t ξ => ∃ g, Wit κ T r g ∧ g ↾ (domain t) = t ∧ g ‘ (domain t) = ξ
  have hQ : ℒₛₑₜ-relation Q := by unfold Q; clear * - hW; definability
  let a₀ := f₀ ‘ 0
  have ha₀ : a₀ ∈ κ := value_mem h₀.1 zero_mem_ω
  have hex : ∀ t, ∃ ξ, (Q t ξ ∧ ∀ η ∈ ξ, ¬ Q t η) ∨ ((∀ η ∈ κ, ¬ Q t η) ∧ ξ = a₀) := fun t => by
    by_cases h : ∃ η ∈ κ, Q t η
    · obtain ⟨η, hη, hq⟩ := h
      obtain ⟨ξ, ⟨-, h₁, h₂⟩, -⟩ := exists_least_ordinal (Q t) (by clear * - hQ; definability)
        ⟨η, IsOrdinal.of_mem hη, hq⟩
      exact ⟨ξ, .inl ⟨h₁, h₂⟩⟩
    · push Not at h; exact ⟨a₀, .inr ⟨h, rfl⟩⟩
  have hQκ : ∀ t ∈ finSeq κ, ∀ ξ, Q t ξ → ξ ∈ κ := by
    rintro t ht ξ ⟨g, hg, -, rfl⟩
    exact value_mem hg.1 (fs_dom ht).1
  have huniq : ∀ t ∈ finSeq κ, ∀ ξ ξ', (Q t ξ ∧ ∀ η ∈ ξ, ¬ Q t η) → (Q t ξ' ∧ ∀ η ∈ ξ', ¬ Q t η) →
      ξ = ξ' := fun t ht ξ ξ' h h' => by
    have := IsOrdinal.of_mem (hQκ t ht _ h.1)
    have := IsOrdinal.of_mem (hQκ t ht _ h'.1)
    rcases IsOrdinal.mem_trichotomy (α := ξ) (β := ξ') with hl | hl | hl
    exacts [absurd h.1 (h'.2 _ hl), hl, absurd h'.1 (h.2 _ hl)]
  obtain ⟨S, hS⟩ := separation_exists (finSeq κ ×ˢ κ) (fun p =>
    (Q (kpair.π₁ p) (kpair.π₂ p) ∧ ∀ η ∈ kpair.π₂ p, ¬ Q (kpair.π₁ p) η) ∨
      ((∀ η ∈ κ, ¬ Q (kpair.π₁ p) η) ∧ kpair.π₂ p = a₀)) (by
        clear_value Q a₀; clear * - hQ; definability)
  have hSf : S ∈ κ ^ finSeq κ := by
    refine mem_function.intro (fun p hp => ((hS p).1 hp).1) fun t ht => ?_
    obtain ⟨ξ, hξ⟩ := hex t
    have hξκ : ξ ∈ κ := by
      rcases hξ with h | h; exacts [hQκ t ht _ h.1, h.2 ▸ ha₀]
    refine ⟨ξ, (hS _).2 ⟨kpair_mem_iff.2 ⟨ht, hξκ⟩, by simpa using hξ⟩, fun ξ' h' => ?_⟩
    obtain ⟨h₁, h'⟩ := (hS _).1 h'
    have hξ'κ := (kpair_mem_iff.1 h₁).2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h'
    rcases hξ with h | h <;> rcases h' with h' | h'
    · exact huniq t ht _ _ h' h
    · exact absurd h.1 (h'.1 _ hξκ)
    · exact absurd h'.1 (h.1 _ hξ'κ)
    · rw [h.2, h'.2]
  obtain ⟨f, hf, hfv⟩ := exists_rec_function (fun t => S ‘ t) (by clear * -; definability)
    fun t ht => value_mem hSf ht
  have hval : ∀ n ∈ (ω : M), (∃ g, Wit κ T r g ∧ g ↾ n = f ↾ n) →
      Q (f ↾ n) (f ‘ n) ∧ ∀ η ∈ f ‘ n, ¬ Q (f ↾ n) η := fun n hn ⟨g, hg, hgn⟩ => by
    have hr := restrict_mem_finSeq hf hn
    have := ((hS _).1 (kpair_value_mem hSf hr)).2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair, ← hfv n hn] at this
    refine this.resolve_right fun h => h.1 (g ‘ n) (value_mem hg.1 hn) ⟨g, hg, ?_⟩
    rw [domain_restrict_of_play hf hn]; exact ⟨hgn, rfl⟩
  have hall : ∀ n ∈ (ω : M), ∃ g, Wit κ T r g ∧ g ↾ n = f ↾ n := by
    apply naturalNumber_induction
    · clear * - hW; definability
    · exact ⟨f₀, h₀, by simp [zero_def]⟩
    · intro n hn ih
      obtain ⟨g, hg, hgn, hgv⟩ := (hval n hn ih).1
      rw [domain_restrict_of_play hf hn] at hgn hgv
      exact ⟨g, hg, by rw [restrict_succ_eq hg.1 hn, restrict_succ_eq hf hn, hgn, hgv]⟩
  refine ⟨f, ⟨hf, fun n hn => ?_⟩, fun n hn g hg hgn hlt => ?_⟩
  · obtain ⟨g, hg, hgn⟩ := hall n hn
    rw [← hgn]; exact hg.2 n hn
  · refine (hval n hn (hall n hn)).2 _ hlt ⟨g, hg, ?_⟩
    rw [domain_restrict_of_play hf hn]; exact ⟨hgn, rfl⟩

/-! ### The lexicographic order -/

lemma identity_value {X x : M} (hx : x ∈ X) : (identity X) ‘ x = x :=
  value_eq (identity_mem_function X) (kpair_mem_identity_iff.2 ⟨hx, rfl⟩)

/-- A rank function for the lexicographic order of the finite sequences from an ordinal. -/
lemma exists_lexRank {κ : M} (hκ : IsOrdinal κ) : ∃ ρ : M, (∀ s ∈ finSeq κ, IsOrdinal (ρ ‘ s)) ∧
    ∀ s ∈ finSeq κ, ∀ t ∈ finSeq κ, ρ ‘ s ∈ ρ ‘ t ↔ SeqLT (identity κ) s t := by
  obtain ⟨E, hE⟩ := separation_exists (finSeq κ ×ˢ finSeq κ)
    (fun p => SeqLT (identity κ) (kpair.π₁ p) (kpair.π₂ p)) (by definability)
  have hE' : ∀ s ∈ finSeq κ, ∀ t ∈ finSeq κ, ⟨s, t⟩ₖ ∈ E ↔ SeqLT (identity κ) s t :=
    fun s hs t ht => by rw [hE]; simp [hs, ht]
  have hwf : WellFoundedOn (finSeq κ) E := fun S hS hne => by
    obtain ⟨z, hz, h⟩ := seqLT_min (i := identity κ) hκ
      (fun x hx => by rwa [identity_value hx]) S hS hne
    exact ⟨z, hz, fun y hy hyz => h y hy ((hE' y (hS y hy) z (hS z hz)).1 hyz)⟩
  obtain ⟨ρ, hρ⟩ := exists_rank hwf
  have hlt : ∀ s ∈ finSeq κ, ∀ t ∈ finSeq κ, SeqLT (identity κ) s t → ρ ‘ s ∈ ρ ‘ t :=
    fun s hs t ht h => hρ.lt ht hs ((hE' s hs t ht).2 h)
  refine ⟨ρ, fun s hs => (hρ.2.2 s hs).1, fun s hs t ht => ⟨fun h => ?_, hlt s hs t ht⟩⟩
  by_cases hst : s = t
  · rw [hst] at h; exact absurd h (mem_irrefl _)
  · refine (seqLT_tot (i := identity κ) hκ (fun x hx => ⟨by rwa [identity_value hx], fun y hy hxy =>
      by rwa [identity_value hx, identity_value hy] at hxy⟩) s hs t ht hst).resolve_right
      fun h' => ?_
    have := (hρ.2.2 s hs).1
    exact mem_irrefl _ (IsOrdinal.toIsTransitive.transitive _ (hlt t ht s hs h') _ h)

/-- The lexicographic order of longer initial segments refines that of shorter ones. -/
lemma seqLT_mono {κ f g n k : M} (hf : f ∈ κ ^ (ω : M)) (hg : g ∈ κ ^ (ω : M)) (hn : n ∈ (ω : M))
    (hk : k ∈ (ω : M)) (hnk : n ⊆ k) (h : SeqLT (identity κ) (f ↾ n) (g ↾ n)) :
    SeqLT (identity κ) (f ↾ k) (g ↾ k) := by
  simp only [SeqLT, domain_restrict_of_play hf hn, domain_restrict_of_play hg hn,
    domain_restrict_of_play hf hk, domain_restrict_of_play hg hk] at h ⊢
  rcases h with h | ⟨-, i, hi, h₁, h₂⟩
  · exact absurd h (mem_irrefl _)
  · have hin := (IsOrdinal.nat hn).transitive _ hi
    rw [restrict_restrict_of_subset hin, restrict_restrict_of_subset hin] at h₁
    rw [value_restrict hf hn hi, value_restrict hg hn hi] at h₂
    refine .inr ⟨trivial, i, hnk i hi, ?_, ?_⟩
    · rw [restrict_restrict_of_subset (subset_trans hin hnk),
        restrict_restrict_of_subset (subset_trans hin hnk), h₁]
    · rwa [value_restrict hf hk (hnk i hi), value_restrict hg hk (hnk i hi)]

end ADPlus
