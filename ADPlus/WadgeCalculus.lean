import ADPlus.Theta

/-!
# Calculus of Wadge ranks

`IsWRk ρ` says that `ρ` is the function assigning to every set of reals its Wadge rank. Under
`AD + DC_ℝ` it exists. The rules needed later: the rank increases strictly along the strict Wadge
order, complementary sets have the same rank, if the rank of `A` is at most that of `B` then `A` or
its complement is reducible to `B`, and the ranks form an initial segment of the ordinals.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The complement of the complement of a set of reals. -/
lemma sdiff_sdiff_reals {A : M} (hA : A ⊆ (ω : M) ^ (ω : M)) :
    ((ω : M) ^ (ω : M)) \ (((ω : M) ^ (ω : M)) \ A) = A := by
  ext x; simp only [mem_sdiff_iff]
  exact ⟨fun ⟨hx, h⟩ => by by_contra h'; exact h ⟨hx, h'⟩, fun hx => ⟨hA x hx, fun h => h.2 hx⟩⟩

lemma sdiff_subset_reals (A : M) : ((ω : M) ^ (ω : M)) \ A ⊆ (ω : M) ^ (ω : M) :=
  fun _ hx => (mem_sdiff_iff.1 hx).1

/-- `ρ` is the Wadge rank function of `M`. -/
def IsWRk (ρ : M) : Prop := IsWadgeRankFunction ((ω : M) ^ (ω : M)) ρ

lemma AD.exists_isWRk (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) : ∃ ρ : M, IsWRk ρ :=
  hAD.exists_wadgeRank hM hDC (isReals_iff.2 rfl)

namespace IsWRk

variable {ρ A B : M} (h : IsWRk ρ)

include h

lemma mem_function : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := by
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  have h₁ := (isWadgeRankFunction_iff hE).1 h
  exact h₁.2.1 ▸ h₁.1.mem_function

lemma isWadgeRank (hA : A ⊆ (ω : M) ^ (ω : M)) : IsWadgeRank ((ω : M) ^ (ω : M)) A (ρ ‘ A) :=
  ⟨ρ, h, app_iff.2 (kpair_value_mem h.mem_function (mem_power_iff.2 hA))⟩

lemma isOrdinal (hA : A ⊆ (ω : M) ^ (ω : M)) : IsOrdinal (ρ ‘ A) := by
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  exact (((isWadgeRankFunction_iff hE).1 h).2.2 A (mem_power_iff.2 hA)).1

lemma lt (hA : A ⊆ (ω : M) ^ (ω : M)) (hB : B ⊆ (ω : M) ^ (ω : M)) (hAB : WLT A B) :
    ρ ‘ A ∈ ρ ‘ B := by
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  exact ((isWadgeRankFunction_iff hE).1 h).lt (mem_power_iff.2 hB) (mem_power_iff.2 hA)
    ((hE _ _).2 ⟨⟨hA, hB⟩, hAB⟩)

/-- The ranks form an initial segment. -/
lemma exists_eq (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hB : B ⊆ (ω : M) ^ (ω : M)) {ξ : M}
    (hξ : ξ ∈ ρ ‘ B) : ∃ C ⊆ (ω : M) ^ (ω : M), ρ ‘ C = ξ := by
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨C, hC, hCξ⟩ := ((isWadgeRankFunction_iff hE).1 h).exists_eq (wadgeRel_wf hM hAD hDC hE)
    (mem_power_iff.2 hB) hξ
  exact ⟨C, mem_power_iff.1 hC, hCξ⟩

lemma compl (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hA : A ⊆ (ω : M) ^ (ω : M)) :
    ρ ‘ (((ω : M) ^ (ω : M)) \ A) = ρ ‘ A :=
  IsWadgeRank.unique hM hAD hDC (isReals_iff.2 rfl) (h.isWadgeRank (sdiff_subset_reals A))
    ((h.isWadgeRank hA).compl hM hAD hDC (isReals_iff.2 rfl) fun x => (mem_sdiff_iff :
      x ∈ ((ω : M) ^ (ω : M)) \ A ↔ _))

lemma le_of_wle (hB : B ⊆ (ω : M) ^ (ω : M)) (hAB : WLE A B) : ρ ‘ A ⊆ ρ ‘ B := by
  have hA := hAB.subset
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  have h₁ := (isWadgeRankFunction_iff hE).1 h
  intro ξ hξ
  obtain ⟨C, hC, hCA, hξ⟩ := ((h₁.2.2 A (mem_power_iff.2 hA)).2 ξ).1 hξ
  obtain ⟨⟨hC', -⟩, h₂, h₃⟩ := (hE _ _).1 hCA
  exact ((h₁.2.2 B (mem_power_iff.2 hB)).2 ξ).2
    ⟨C, hC, (hE _ _).2 ⟨⟨hC', hB⟩, h₂.trans hAB, fun h => h₃ (hAB.trans h)⟩, hξ⟩

/-- If the rank of `A` is at most that of `B`, then `A` or its complement is reducible to `B`. -/
lemma wle_or (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hA : A ⊆ (ω : M) ^ (ω : M))
    (hB : B ⊆ (ω : M) ^ (ω : M)) (hle : ρ ‘ A ⊆ ρ ‘ B) :
    WLE A B ∨ WLE (((ω : M) ^ (ω : M)) \ A) B := by
  rcases hAD.wadge hM B hA with h₁ | h₁
  · exact .inl h₁
  by_cases h₂ : WLE A (((ω : M) ^ (ω : M)) \ B)
  · have := h₂.compl
    rw [sdiff_sdiff_reals hB] at this
    exact .inr this
  · have := h.lt (sdiff_subset_reals B) hA ⟨h₁, h₂⟩
    rw [h.compl hM hAD hDC hB] at this
    exact absurd (hle _ this) (mem_irrefl _)

/-- A set of smaller or equal rank is the preimage of `B` or of its complement. -/
lemma wle_or' (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hA : A ⊆ (ω : M) ^ (ω : M))
    (hB : B ⊆ (ω : M) ^ (ω : M)) (hle : ρ ‘ A ⊆ ρ ‘ B) :
    WLE A B ∨ WLE A (((ω : M) ^ (ω : M)) \ B) := by
  refine (h.wle_or hM hAD hDC hA hB hle).imp_right fun h' => ?_
  have := h'.compl
  rwa [sdiff_sdiff_reals hA] at this

end IsWRk

end ADPlus
