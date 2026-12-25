import ADPlus.WadgeRank
import ADPlus.SmallSets

/-!
# The ordinal `Θ` and Wadge ranks

`BelowTheta R α` was defined without mentioning `Θ`. Here `Θ` is shown to exist (`exists_theta`),
and to be an upper bound of the Wadge ranks (`IsWadgeRank.belowTheta`). Complementary sets have the
same Wadge rank (`IsWadgeRank.compl`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

lemma surj_isRank [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {R α g E : M} (hα : IsOrdinal α) (hg : g ∈ α ^ R)
    (hs : ∀ y ∈ α, ∃ x ∈ R, g ‘ x = y)
    (hE : ∀ y x, ⟨y, x⟩ₖ ∈ E ↔ (y ∈ R ∧ x ∈ R) ∧ g ‘ y ∈ g ‘ x) :
    IsRankFunction R E g ∧ WellFoundedOn R E := by
  have ho : ∀ x ∈ R, IsOrdinal (g ‘ x) := fun x hx => IsOrdinal.of_mem (value_mem hg hx)
  refine ⟨⟨IsFunction.of_mem hg, domain_eq_of_mem_function hg, fun x hx => ⟨ho x hx,
    fun ξ => ⟨fun h => ?_, ?_⟩⟩⟩, fun S hS hne => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hs ξ (hα.transitive _ (value_mem hg hx) _ h)
    exact ⟨y, hy, (hE _ _).2 ⟨⟨hy, hx⟩, h⟩, mem_succ_self _⟩
  · rintro ⟨y, hy, hyx, hξ⟩
    have hyx := ((hE _ _).1 hyx).2
    rcases mem_succ_iff.1 hξ with rfl | hξ
    · exact hyx
    · exact (ho x hx).transitive _ hyx _ hξ
  · obtain ⟨z, hz, h⟩ := exists_least_value (S := S) (fun x => g ‘ x) (by definability)
      (fun x hx => ho x (hS x hx)) hne
    exact ⟨z, hz, fun y hy hyz => h y hy ((hE _ _).1 hyz).2⟩

/-- The ordinals below `Θ` form an initial segment. -/
lemma BelowTheta.mem [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {R α β : M} (h : BelowTheta R α) (hβ : β ∈ α) :
    BelowTheta R β := by
  classical
  obtain ⟨ho, h⟩ := h
  have hαo := isOrd_iff.1 ho
  refine ⟨isOrd_iff.2 (IsOrdinal.of_mem hβ), ?_⟩
  rcases h with h | ⟨g, hg⟩
  · exact absurd hβ (h β)
  by_cases h0 : IsEmp β
  · exact .inl h0
  simp only [IsEmp, not_forall, not_not] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨hg, hgs⟩ := isSurj_iff.1 hg
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := R) (Y := β) (fun x => if g ‘ x ∈ β then g ‘ x else b)
    (by
      change ℒₛₑₜ-relation (fun y x : M => y = if g ‘ x ∈ β then g ‘ x else b)
      simp only [eq_ite_iff]; clear * -; definability) fun x _ => by
      split_ifs with h
      · exact h
      · exact hb
  refine .inr ⟨f, isSurj_iff.2 ⟨hf, fun y hy => ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := hgs y (hαo.transitive _ hβ _ hy)
  exact ⟨x, hx, value_eq hf ((hfr _ _).2 ⟨hx, by simp [hy]⟩)⟩

/-- **`Θ` exists**: for every set `R` there is a least nonzero ordinal onto which `R` cannot be
mapped, and `BelowTheta R α` says that `α` is smaller than it. -/
theorem exists_theta (hM : M ⊨ ZF) (R : M) :
    ∃ Θ : M, IsOrd Θ ∧ (∃ x, x ε Θ) ∧ (¬ ∃ g, IsSurj g R Θ) ∧ ∀ α, BelowTheta R α ↔ α ε Θ := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  -- the images of `R` form a set
  let Q : M → M → Prop := fun E α => IsOrdinal α ∧ ∃ g, g ∈ α ^ R ∧ (∀ y ∈ α, ∃ x ∈ R, g ‘ x = y) ∧
    ∀ y x, ⟨y, x⟩ₖ ∈ E ↔ (y ∈ R ∧ x ∈ R) ∧ g ‘ y ∈ g ‘ x
  have hQ : ℒₛₑₜ-relation Q := by unfold Q; clear * -; definability
  have huniq : ∀ E α β : M, Q E α → Q E β → β ⊆ α := by
    rintro E α β ⟨ho, g, hg, hgs, h⟩ ⟨ho', g', hg', hgs', h'⟩ ξ hξ
    obtain ⟨hr, hwf⟩ := surj_isRank ho hg hgs h
    obtain ⟨hr', -⟩ := surj_isRank ho' hg' hgs' h'
    obtain ⟨x, hx, rfl⟩ := hgs' ξ hξ
    rw [← hr.eq hwf hr' (subset_refl _) (fun _ _ _ => Iff.rfl) x hx]
    exact value_mem hg hx
  obtain ⟨D, hD⟩ := separation_exists (℘ (R ×ˢ R)) (fun E => ∃ α, Q E α)
    (by clear * - hQ; definability)
  obtain ⟨Z, hZ⟩ := replacement_rel_exists_of_mem_existsUnique D Q (fun E hE => by
    obtain ⟨α, hα⟩ := ((hD E).1 hE).2
    exact ⟨α, hα, fun β hβ => subset_antisymm (huniq E α β hα hβ) (huniq E β α hβ hα)⟩) hQ
  have hZ' : ∀ α : M, α ∈ Z ↔ IsOrdinal α ∧ ∃ g, IsSurj g R α := fun α => by
    rw [hZ]
    constructor
    · rintro ⟨E, -, ho, g, hg, hgs, -⟩; exact ⟨ho, g, isSurj_iff.2 ⟨hg, hgs⟩⟩
    · rintro ⟨ho, g, hg⟩
      obtain ⟨hg, hgs⟩ := isSurj_iff.1 hg
      obtain ⟨E, hE⟩ := separation_exists (R ×ˢ R)
        (fun p => g ‘ (kpair.π₁ p) ∈ g ‘ (kpair.π₂ p)) (by clear * -; definability)
      have : Q E α := ⟨ho, g, hg, hgs, fun y x => by
        rw [hE, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]⟩
      exact ⟨E, (hD E).2 ⟨mem_power_iff.2 fun p hp => ((hE p).1 hp).1, α, this⟩, this⟩
  have hbt : ∀ α : M, BelowTheta R α ↔ α ∈ insert (∅ : M) Z := fun α => by
    rw [mem_insert, hZ', BelowTheta, isEmp_iff, isOrd_iff]
    constructor
    · rintro ⟨ho, h | h⟩; exacts [.inl h, .inr ⟨ho, h⟩]
    · rintro (rfl | ⟨ho, h⟩); exacts [⟨.empty, .inl rfl⟩, ⟨ho, .inr h⟩]
  have hΘ : IsOrdinal (insert (∅ : M) Z) := IsOrdinal.of_transitive_of_isOrdinal
    ⟨fun α hα β hβ => (hbt β).1 (((hbt α).2 hα).mem hβ)⟩ fun α hα => isOrd_iff.1 ((hbt α).2 hα).1
  exact ⟨insert ∅ Z, isOrd_iff.2 hΘ, ⟨∅, mem_iff_mem.2 (mem_insert.2 (.inl rfl))⟩,
    fun h => mem_irrefl _ ((hbt _).1 ⟨isOrd_iff.2 hΘ, .inr h⟩), hbt⟩

theorem IsWadgeRank.belowTheta (hM : M ⊨ ZF) {R B α : M} (hR : IsReals R) (h : IsWadgeRank R B α) :
    BelowTheta R α := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isReals_iff.1 hR
  obtain ⟨ρ, hρ, hBα⟩ := h
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  have h₁ := (isWadgeRankFunction_iff hE).1 hρ
  have hf : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := h₁.2.1 ▸ h₁.1.mem_function
  have hBP := (mem_of_mem_functions hf (app_iff.1 hBα)).1
  obtain rfl := value_eq hf (app_iff.1 hBα)
  obtain ⟨hαo, hα⟩ := h₁.2.2 B hBP
  refine ⟨isOrd_iff.2 hαo, ?_⟩
  -- every `ξ < ρ(B)` is the rank of some `C < B`
  have key : ∀ ξ ∈ ρ ‘ B, ∃ C ∈ ℘ ((ω : M) ^ (ω : M)), ⟨C, B⟩ₖ ∈ E ∧ ρ ‘ C = ξ := by
    intro ξ hξ
    obtain ⟨C₀, hC₀, hC₀B, hξ₀⟩ := (hα ξ).1 hξ
    obtain ⟨β, ⟨hβ, ⟨C, hC, hCB, hξC, rfl⟩, hmin⟩, -⟩ := exists_least_ordinal
      (fun β => ∃ C ∈ ℘ ((ω : M) ^ (ω : M)), ⟨C, B⟩ₖ ∈ E ∧ ξ ∈ succ (ρ ‘ C) ∧ ρ ‘ C = β)
      (by clear * -; definability) ⟨_, (h₁.2.2 _ hC₀).1, _, hC₀, hC₀B, hξ₀, rfl⟩
    refine ⟨C, hC, hCB, ?_⟩
    rcases mem_succ_iff.1 hξC with h | h
    · exact h.symm
    · obtain ⟨C', hC', hC'C, hξ'⟩ := ((h₁.2.2 C hC).2 ξ).1 h
      refine absurd ⟨C', hC', ?_, hξ', rfl⟩ (hmin _ (h₁.lt hC hC' hC'C))
      obtain ⟨⟨a, b⟩, c, d⟩ := (hE _ _).1 hC'C
      obtain ⟨⟨a', b'⟩, c', d'⟩ := (hE _ _).1 hCB
      exact (hE _ _).2 ⟨⟨a, b'⟩, c.trans c', fun h => d' (h.trans c)⟩
  rcases Classical.em (∃ ξ₀, ξ₀ ∈ ρ ‘ B) with ⟨ξ₀, hξ₀⟩ | hemp
  case inr => exact .inl fun ξ hξ => hemp ⟨ξ, hξ⟩
  obtain ⟨X, hX⟩ := separation_exists (℘ ((ω : M) ^ (ω : M))) (fun C => ⟨C, B⟩ₖ ∈ E)
    (by clear * -; definability)
  obtain ⟨g, hgf, hgd, hgr⟩ := isRealImage_wle B (X := X) fun A hA =>
      ((hE _ _).1 ((hX A).1 hA).2).2.1
  classical
  obtain ⟨s, hs, hsr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := ρ ‘ B)
    (fun x => if ρ ‘ (g ‘ x) ∈ ρ ‘ B then ρ ‘ (g ‘ x) else ξ₀) (by
      change ℒₛₑₜ-relation (fun y x : M => y = if ρ ‘ (g ‘ x) ∈ ρ ‘ B then ρ ‘ (g ‘ x) else ξ₀)
      simp only [eq_ite_iff]; clear * -; definability)
    fun x _ => by split_ifs with h <;> assumption
  refine .inr ⟨s, isSurj_iff.2 ⟨hs, fun ξ hξ => ?_⟩⟩
  obtain ⟨C, hC, hCB, rfl⟩ := key ξ hξ
  obtain ⟨x, hxC⟩ := mem_range_iff.1 (hgr C ((hX C).2 ⟨hC, hCB⟩))
  have hx := hgd x (mem_domain_of_kpair_mem hxC)
  replace hxC : g ‘ x = C := value_eq hgf.mem_function hxC
  refine ⟨x, hx, value_eq hs ((hsr _ _).2 ⟨hx, ?_⟩)⟩
  simp [hxC, hξ]

theorem IsWadgeRank.compl (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R B B' α : M}
    (hR : IsReals R) (h : IsWadgeRank R B α) (hB' : ∀ x, x ε B' ↔ x ε R ∧ ¬ x ε B) :
    IsWadgeRank R B' α := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isReals_iff.1 hR
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨ρ, hρ, hB⟩ := h
  have h₁ := (isWadgeRankFunction_iff hE).1 hρ
  have hwf := wadgeRel_wf hM hAD hDC hE
  have hf : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := h₁.2.1 ▸ h₁.1.mem_function
  have hBP := (mem_of_mem_functions hf (app_iff.1 hB)).1
  obtain rfl := value_eq hf (app_iff.1 hB)
  have hc : ∀ A : M, ((ω : M) ^ (ω : M)) \ A ∈ ℘ ((ω : M) ^ (ω : M)) := fun A =>
    mem_power_iff.2 fun x hx => (mem_sdiff_iff.1 hx).1
  have hcc : ∀ A ∈ ℘ ((ω : M) ^ (ω : M)),
      ((ω : M) ^ (ω : M)) \ (((ω : M) ^ (ω : M)) \ A) = A := fun A hA => by
    ext x; simp only [mem_sdiff_iff]
    exact ⟨fun ⟨hx, h⟩ => by by_contra h'; exact h ⟨hx, h'⟩,
      fun hx => ⟨mem_power_iff.1 hA x hx, fun h => h.2 hx⟩⟩
  have hEc : ∀ A C, ⟨A, C⟩ₖ ∈ E → ⟨((ω : M) ^ (ω : M)) \ A, ((ω : M) ^ (ω : M)) \ C⟩ₖ ∈ E :=
    fun A C h => by
      obtain ⟨⟨hA, hC⟩, h, h'⟩ := (hE _ _).1 h
      refine (hE _ _).2 ⟨⟨mem_power_iff.1 (hc A), mem_power_iff.1 (hc C)⟩, h.compl, fun h'' =>
          h' ?_⟩
      have := h''.compl
      rwa [hcc A (mem_power_iff.2 hA), hcc C (mem_power_iff.2 hC)] at this
  have key : ∀ A ∈ ℘ ((ω : M) ^ (ω : M)), ρ ‘ (((ω : M) ^ (ω : M)) \ A) = ρ ‘ A := by
    obtain ⟨S, hS⟩ := separation_exists (℘ ((ω : M) ^ (ω : M)))
      (fun A => ρ ‘ (((ω : M) ^ (ω : M)) \ A) ≠ ρ ‘ A) (by clear * -; definability)
    by_contra! hne
    obtain ⟨A, hA, hne⟩ := hne
    obtain ⟨z, hz, hmin⟩ := hwf S (fun x hx => ((hS x).1 hx).1) ⟨A, (hS A).2 ⟨hA, hne⟩⟩
    obtain ⟨hzP, hzne⟩ := (hS z).1 hz
    have heq : ∀ y ∈ ℘ ((ω : M) ^ (ω : M)), ⟨y, z⟩ₖ ∈ E → ρ ‘ (((ω : M) ^ (ω : M)) \ y) = ρ ‘ y :=
      fun y hy hyz => by by_contra hcon; exact hmin y ((hS y).2 ⟨hy, hcon⟩) hyz
    refine hzne ?_
    ext ξ
    rw [(h₁.2.2 _ (hc z)).2, (h₁.2.2 z hzP).2]
    constructor
    · rintro ⟨y, hy, hyz, hξ⟩
      have h := hEc _ _ hyz
      rw [hcc z hzP] at h
      have h' := heq _ (hc y) h
      rw [hcc y hy] at h'
      exact ⟨_, hc y, h, h' ▸ hξ⟩
    · rintro ⟨y, hy, hyz, hξ⟩
      exact ⟨_, hc y, hEc _ _ hyz, (heq y hy hyz).symm ▸ hξ⟩
  obtain rfl : B' = ((ω : M) ^ (ω : M)) \ B := by
    ext x; rw [mem_sdiff_iff]; exact hB' x
  exact ⟨ρ, hρ, app_iff.2 (key B hBP ▸ kpair_value_mem hf (hc B))⟩

end ADPlus
