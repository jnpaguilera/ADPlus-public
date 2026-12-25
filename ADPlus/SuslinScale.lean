import ADPlus.LeftmostWitness

/-!
# Existence of scales

`exists_scale`: preimages of Suslin sets under continuous functions have scales.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `h` is a continuous function from `γ^ω` to the reals. -/
def ContOn (γ h : M) : Prop := h ∈ ((ω : M) ^ (ω : M)) ^ (γ ^ (ω : M)) ∧
  ∀ p ∈ γ ^ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ γ ^ (ω : M), q ↾ k = p ↾ k →
    (h ‘ q) ‘ n = (h ‘ p) ‘ n

/-- The limit of a sequence of elements of `A` along which the leftmost witnesses converge. -/
lemma mem_of_limit {γ κ T h B A Φ X x : M} (hc : ContOn γ h)
    (hT : ∀ r ∈ (ω : M) ^ (ω : M), r ∈ B ↔ ∃ f, Wit κ T r f)
    (hA : ∀ p, p ∈ A ↔ p ∈ γ ^ (ω : M) ∧ h ‘ p ∈ B) (hΦ : ∀ p ∈ A, Wit κ T (h ‘ p) (Φ ‘ p))
    (hx : x ∈ γ ^ (ω : M)) (hXA : ∀ k ∈ (ω : M), X ‘ k ∈ A)
    (hX : ∀ n ∈ (ω : M), ∃ N ∈ (ω : M), ∀ k ∈ (ω : M), N ⊆ k → (X ‘ k) ↾ n = x ↾ n)
    (hev : ∀ n ∈ (ω : M), ∃ N ∈ (ω : M), ∀ k ∈ (ω : M), N ⊆ k →
      (Φ ‘ (X ‘ k)) ‘ n = (Φ ‘ (X ‘ N)) ‘ n) : x ∈ A := by
  refine (hA x).2 ⟨hx, (hT _ (value_mem hc.1 hx)).2 ?_⟩
  have hXγ : ∀ k ∈ (ω : M), X ‘ k ∈ γ ^ (ω : M) := fun k hk => ((hA _).1 (hXA k hk)).1
  have hw : ∀ k ∈ (ω : M), Wit κ T (h ‘ (X ‘ k)) (Φ ‘ (X ‘ k)) := fun k hk => hΦ _ (hXA k hk)
  obtain ⟨g, hg, hgv⟩ := exists_seq_of_unique (C := κ) (fun n ξ => ∃ N ∈ (ω : M), ∀ k ∈ (ω : M),
    N ⊆ k → (Φ ‘ (X ‘ k)) ‘ n = ξ) (by clear * -; definability) (fun n hn => by
      obtain ⟨N, hN, h'⟩ := hev n hn
      exact ⟨_, value_mem (hw N hN).1 hn, N, hN, h'⟩) (by
      rintro n ξ ξ' ⟨N, hN, h₁⟩ ⟨N', hN', h₂⟩ _ _
      obtain ⟨m, hm, hNm, hN'm⟩ := exists_nat_max hN hN'
      rw [← h₁ m hm hNm, h₂ m hm hN'm])
  refine ⟨g, hg, fun n hn => ?_⟩
  obtain ⟨N, hN, h'⟩ := eventually_forall (fun i k => (h ‘ (X ‘ k)) ‘ i = (h ‘ x) ‘ i ∧
      (Φ ‘ (X ‘ k)) ‘ i = g ‘ i) (by clear * -; definability) (fun i hi => by
        obtain ⟨m, hm, h₁⟩ := hc.2 x hx i hi
        obtain ⟨N₁, hN₁, h₂⟩ := hX m hm
        obtain ⟨N₂, hN₂, h₃⟩ := hgv i hi
        obtain ⟨N, hN, h₁N, h₂N⟩ := exists_nat_max hN₁ hN₂
        exact ⟨N, hN, fun k hk hNk => ⟨h₁ _ (hXγ k hk) (h₂ k hk (subset_trans h₁N hNk)),
          h₃ k hk (subset_trans h₂N hNk)⟩⟩) n hn
  have h₁ := h' N hN (subset_refl _)
  have e₁ : (h ‘ (X ‘ N)) ↾ n = (h ‘ x) ↾ n := restrict_eq_of_agree (value_mem hc.1 (hXγ N hN))
    (value_mem hc.1 hx) hn fun i hi => (h₁ i hi).1
  have e₂ : (Φ ‘ (X ‘ N)) ↾ n = g ↾ n := restrict_eq_of_agree (hw N hN).1 hg hn
    fun i hi => (h₁ i hi).2
  rw [← e₁, ← e₂]; exact (hw N hN).2 n hn

/-- **Sets with a Suslin representation have scales.** -/
theorem exists_scale {γ κ T h B A : M} (hκ : IsOrdinal κ) (hc : ContOn γ h)
    (hT : ∀ r ∈ (ω : M) ^ (ω : M), r ∈ B ↔ ∃ f, Wit κ T r f)
    (hA : ∀ p, p ∈ A ↔ p ∈ γ ^ (ω : M) ∧ h ‘ p ∈ B) : ∃ φ : M, IsScale γ A φ := by
  have hL := leftWit_definable κ T
  -- the function that gives the leftmost witnesses
  obtain ⟨Φ, hΦ⟩ := separation_exists (A ×ˢ (κ ^ (ω : M) : M))
    (fun p => LeftWit κ T (h ‘ (kpair.π₁ p)) (kpair.π₂ p)) (by clear * - hL; definability)
  have hΦ' : ∀ p f, ⟨p, f⟩ₖ ∈ Φ ↔ (p ∈ A ∧ f ∈ κ ^ (ω : M)) ∧ LeftWit κ T (h ‘ p) f :=
    fun p f => by rw [hΦ, kpair_mem_iff]; simp
  have hΦf : Φ ∈ (κ ^ (ω : M)) ^ A := by
    refine mem_function.intro (fun p hp => ((hΦ p).1 hp).1) fun p hp => ?_
    obtain ⟨hpγ, hpB⟩ := (hA p).1 hp
    obtain ⟨f₀, hf₀⟩ := (hT _ (value_mem hc.1 hpγ)).1 hpB
    obtain ⟨f, hf⟩ := exists_leftWit hκ hf₀
    exact ⟨f, (hΦ' _ _).2 ⟨⟨hp, hf.1.1⟩, hf⟩, fun g hg => (((hΦ' _ _).1 hg).2).unique hκ hf⟩
  have hw : ∀ p ∈ A, Wit κ T (h ‘ p) (Φ ‘ p) := fun p hp =>
    ((hΦ' _ _).1 (kpair_value_mem hΦf hp)).2.1
  obtain ⟨ρ, hρ, hρlt⟩ := exists_lexRank hκ
  obtain ⟨φ, hφ⟩ := exists_graph' ((ω : M) ×ˢ A)
    (fun q => ρ ‘ ((Φ ‘ (kpair.π₂ q)) ↾ (succ (kpair.π₁ q)))) (by clear * -; definability)
  have hφv : ∀ k ∈ (ω : M), ∀ p ∈ A, φ ‘ ⟨k, p⟩ₖ = ρ ‘ ((Φ ‘ p) ↾ (succ k)) := fun k hk p hp => by
    rw [hφ _ (kpair_mem_iff.2 ⟨hk, hp⟩), kpair.π₁_kpair, kpair.π₂_kpair]
  have hfs : ∀ k ∈ (ω : M), ∀ p ∈ A, (Φ ‘ p) ↾ (succ k) ∈ finSeq κ := fun k hk p hp =>
    restrict_mem_finSeq (hw p hp).1 (ω_succ_closed hk)
  refine ⟨φ, fun k hk p hp => ?_, fun k hk n hn hnk p hp q hq h' => ?_, fun X x hx hXA hX hev => ?_⟩
  · rw [hφv k hk p hp]; exact hρ _ (hfs k hk p hp)
  · rw [hφv n hn p hp, hφv n hn q hq, hρlt _ (hfs n hn q hq) _ (hfs n hn p hp)] at h'
    rw [hφv k hk p hp, hφv k hk q hq, hρlt _ (hfs k hk q hq) _ (hfs k hk p hp)]
    refine seqLT_mono (hw q hq).1 (hw p hp).1 (ω_succ_closed hn) (ω_succ_closed hk) ?_ h'
    intro i hi
    have := IsOrdinal.nat hn; have := IsOrdinal.nat hk
    rcases mem_succ_iff.1 hi with rfl | hi
    · rcases IsOrdinal.subset_iff.1 hnk with rfl | h
      exacts [mem_succ_self _, mem_succ_iff.2 (.inr h)]
    · exact mem_succ_iff.2 (.inr (hnk i hi))
  · refine mem_of_limit hc hT hA hw hx hXA hX fun n hn => ?_
    obtain ⟨N, hN, h'⟩ := hev n hn
    refine ⟨N, hN, fun k hk hNk => ?_⟩
    have h₁ := h' k hk hNk
    rw [hφv n hn _ (hXA k hk), hφv n hn _ (hXA N hN)] at h₁
    have hs := hfs n hn _ (hXA k hk)
    have ht := hfs n hn _ (hXA N hN)
    have : (Φ ‘ (X ‘ k)) ↾ (succ n) = (Φ ‘ (X ‘ N)) ↾ (succ n) := by
      by_contra hne
      rcases seqLT_tot (i := identity κ) hκ (fun x hx => ⟨by rwa [identity_value hx],
        fun y hy hxy => by rwa [identity_value hx, identity_value hy] at hxy⟩) _ hs _ ht hne
        with h₂ | h₂
      · have := (hρlt _ hs _ ht).2 h₂; rw [h₁] at this; exact mem_irrefl _ this
      · have := (hρlt _ ht _ hs).2 h₂; rw [h₁] at this; exact mem_irrefl _ this
    exact agree_of_restrict_eq (hw _ (hXA k hk)).1 (hw _ (hXA N hN)).1 (ω_succ_closed hn) this
      (mem_succ_self n)

end ADPlus
