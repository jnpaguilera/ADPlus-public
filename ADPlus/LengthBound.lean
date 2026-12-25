import ADPlus.SmallSets
import ADPlus.Evaluation

/-!
# A bound for the lengths of prewellorderings below a set of reals

For every set `B` there is an ordinal `θ` which is an image of the reals, such that no
prewellordering of length at least `θ` obtained from a sequence of `θ` sets of reals is Wadge
reducible to `B` (`exists_bound`). Compare Larson, *Extensions of the Axiom of Determinacy*, Lemma
8.15.

The sets reducible to `B` are coded by reals. Rank the pairs `⟨r, a⟩`, where `r` codes a set whose
strict part is a wellfounded relation, by the rank of `a` in this relation, and let `θ` exceed all
these ranks. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `a ≤ b` in the relation with code `r` -/
def CLE (j e B r a b : M) : Prop :=
  ∃ z ∈ pre (subsetOf e modSet r) B, nth j z 0 = a ∧ nth j z 1 = b

lemma cle_definable (j e B : M) : ℒₛₑₜ-relation₃ (CLE j e B) := by unfold CLE; definability

def CLT (j e B r a b : M) : Prop := CLE j e B r a b ∧ ¬ CLE j e B r b a

lemma clt_definable (j e B : M) : ℒₛₑₜ-relation₃ (CLT j e B) := by
  have := cle_definable j e B
  unfold CLT; definability

/-- The strict part of the relation with code `r` is wellfounded. -/
def CWF (j e B r : M) : Prop :=
  ∀ S, S ⊆ (ω : M) ^ (ω : M) → (∃ x, x ∈ S) → ∃ z ∈ S, ∀ y ∈ S, ¬ CLT j e B r y z

lemma cwf_definable (j e B : M) : ℒₛₑₜ-predicate (CWF j e B) := by
  have := clt_definable j e B
  unfold CWF; definability

theorem exists_ranks (j e B : M) : ∃ θ ρ : M, IsOrdinal θ ∧ IsRealImage θ ∧
    ∀ r ∈ (ω : M) ^ (ω : M), CWF j e B r → ∀ a ∈ (ω : M) ^ (ω : M), ρ ‘ ⟨r, a⟩ₖ ∈ θ ∧
      ∀ b ∈ (ω : M) ^ (ω : M), CLT j e B r b a → ρ ‘ ⟨r, b⟩ₖ ∈ ρ ‘ ⟨r, a⟩ₖ := by
  have hd₁ := clt_definable j e B
  have hd₂ := cwf_definable j e B
  obtain ⟨P, hP⟩ := separation_exists (((ω : M) ^ (ω : M) : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => CWF j e B (kpair.π₁ p)) (by definability)
  have hP' : ∀ r a, ⟨r, a⟩ₖ ∈ P ↔ (r ∈ (ω : M) ^ (ω : M) ∧ a ∈ (ω : M) ^ (ω : M)) ∧ CWF j e B r :=
    fun r a => by rw [hP, kpair_mem_iff, kpair.π₁_kpair]
  obtain ⟨D, hD⟩ := separation_exists (P ×ˢ P) (fun p => ∃ r a b, p = ⟨⟨r, a⟩ₖ, ⟨r, b⟩ₖ⟩ₖ ∧
    CLT j e B r a b) (by clear * - hd₁; definability)
  have hD' : ∀ p r b, ⟨p, ⟨r, b⟩ₖ⟩ₖ ∈ D ↔
      (p ∈ P ∧ ⟨r, b⟩ₖ ∈ P) ∧ ∃ a, p = ⟨r, a⟩ₖ ∧ CLT j e B r a b :=
    fun p r b => by
      rw [hD, kpair_mem_iff]
      refine and_congr_right fun _ => ⟨?_, fun ⟨a, h, h'⟩ => ⟨r, a, b, by rw [h], h'⟩⟩
      rintro ⟨r', a, b', h, h'⟩
      obtain ⟨h₁, h₂⟩ := kpair_iff.1 h
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₂
      exact ⟨a, h₁, h'⟩
  have hPp : ∀ p ∈ P, ∃ r a, p = ⟨r, a⟩ₖ := fun p hp => by
    obtain ⟨r, -, a, -, h⟩ := mem_prod_iff.1 ((hP p).1 hp).1; exact ⟨r, a, h⟩
  have hwf : WellFoundedOn P D := fun S hS ⟨p, hp⟩ => by
    obtain ⟨r, a, rfl⟩ := hPp p (hS p hp)
    obtain ⟨S', hS'⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun a => ⟨r, a⟩ₖ ∈ S)
      (by clear * -; definability)
    obtain ⟨⟨-, ha⟩, hr⟩ := (hP' r a).1 (hS _ hp)
    obtain ⟨z, hz, hmin⟩ := hr S' (fun x hx => ((hS' x).1 hx).1) ⟨a, (hS' a).2 ⟨ha, hp⟩⟩
    refine ⟨_, ((hS' z).1 hz).2, fun q hq h => ?_⟩
    obtain ⟨-, c, rfl, h'⟩ := (hD' _ _ _).1 h
    exact hmin c ((hS' c).2 ⟨((hP' _ _).1 (hS _ hq)).1.2, hq⟩) h'
  obtain ⟨ρ, hρ⟩ := exists_rank hwf
  have hf : ρ ∈ range ρ ^ P := hρ.2.1 ▸ hρ.1.mem_function
  refine ⟨range ρ, ρ, hρ.isOrdinal_range hwf, ?_, fun r hr hwfr a ha => ?_⟩
  · have hPr : IsRealImage P := (isRealImage_reals.prod isRealImage_reals).mono
      fun p hp => ((hP p).1 hp).1
    refine hPr.image₂ hPr (fun p _ => ρ ‘ p) (by clear * -; definability) fun ξ hξ => ?_
    obtain ⟨p, hp⟩ := mem_range_iff.1 hξ
    exact ⟨p, (mem_of_mem_functions hf hp).1, p, (mem_of_mem_functions hf hp).1,
      (value_eq hf hp).symm⟩
  · have haP := (hP' r a).2 ⟨⟨hr, ha⟩, hwfr⟩
    refine ⟨value_mem hf haP, fun b hb h => ?_⟩
    have hbP := (hP' r b).2 ⟨⟨hr, hb⟩, hwfr⟩
    exact hρ.lt haP hbP ((hD' _ _ _).2 ⟨⟨hbP, haP⟩, b, rfl, h⟩)

/-- The first index of `x` in the sequence `A` is `α`. -/
def IsFirst (A α x : M) : Prop := ⟨α, x⟩ₖ ∈ A ∧ ∀ β ∈ α, ⟨β, x⟩ₖ ∉ A

instance isFirst_definable : ℒₛₑₜ-relation₃[M] IsFirst := by unfold IsFirst; definability

/-- `z` codes a pair `⟨a, b⟩` such that the first index of `a` is at most that of `b`. -/
def InW (j A θ z : M) : Prop :=
  ∃ α ∈ θ, ⟨α, nth j z 0⟩ₖ ∈ A ∧ ∀ β ∈ α, ⟨β, nth j z 1⟩ₖ ∉ A

/-- **The bound**: for every set `B` of reals there is an ordinal `θ`, an image of the reals, such
that no irredundant sequence of length `θ` gives a set `W` reducible to `B`. -/
theorem exists_bound {j : M} (hj : IsCoding j) (B : M) : ∃ θ : M, IsOrdinal θ ∧ (∅ : M) ∈ θ ∧
    IsRealImage θ ∧ ∀ A W : M, (∀ α ∈ θ, ∃ x ∈ (ω : M) ^ (ω : M), IsFirst A α x) →
      (∀ z, z ∈ W ↔ z ∈ (ω : M) ^ (ω : M) ∧ InW j A θ z) → ¬ WLE W B := by
  obtain ⟨e, he⟩ := exists_isEnum_modSet (M := M)
  obtain ⟨δ, ρ, hδ, hδr, hρ⟩ := exists_ranks j e B
  have hθo : IsOrdinal (succ δ) := hδ.succ
  refine ⟨succ δ, hθo, ?_, ?_, fun A W hA hW hle => ?_⟩
  · have h0 : IsOrdinal (∅ : M) := IsOrdinal.empty
    rcases IsOrdinal.mem_trichotomy (α := (∅ : M)) (β := succ δ) with h | h | h
    · exact h
    · exact absurd (h ▸ mem_succ_self δ) not_mem_empty
    · exact absurd h not_mem_empty
  · exact ((isRealImage_singleton δ).union hδr).mono fun x hx => by
      simpa [mem_succ_iff] using hx
  obtain ⟨S, hS, rfl⟩ := hle.exists_pre
  obtain ⟨r, hr, rfl⟩ := exists_subsetOf he hS
  have hio : ∀ α ∈ succ δ, IsOrdinal α := fun α hα => IsOrdinal.of_mem hα
  -- the relation coded by `r`
  have hcle : ∀ a ∈ (ω : M) ^ (ω : M), ∀ b ∈ (ω : M) ^ (ω : M), CLE j e B r a b ↔
      ∃ α ∈ succ δ, ⟨α, a⟩ₖ ∈ A ∧ ∀ β ∈ α, ⟨β, b⟩ₖ ∉ A := fun a ha b hb => by
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩; exact ((hW z).1 hz).2
    · intro h
      obtain ⟨z, hz, h0, h1, -⟩ := exists_code₃ hj ha hb hb
      exact ⟨z, (hW z).2 ⟨hz, by rw [InW, h0, h1]; exact h⟩, h0, h1⟩
  have hlt : ∀ a ∈ (ω : M) ^ (ω : M), ∀ b ∈ (ω : M) ^ (ω : M), ∀ α ∈ succ δ, ∀ β ∈ α,
      IsFirst A β a → IsFirst A α b → CLT j e B r a b := fun a ha b hb α hα β hβ h h' => by
    refine ⟨(hcle a ha b hb).2 ⟨β, hθo.transitive _ hα _ hβ, h.1, fun ξ hξ =>
      h'.2 ξ ((hio α hα).transitive _ hβ _ hξ)⟩, fun hcon => ?_⟩
    obtain ⟨ξ, hξ, hξb, hξa⟩ := (hcle b hb a ha).1 hcon
    have := hio α hα
    have := hio ξ hξ
    rcases IsOrdinal.mem_trichotomy (α := ξ) (β := α) with h₁ | rfl | h₁
    · exact h'.2 ξ h₁ hξb
    · exact hξa β hβ h.1
    · exact hξa β ((hio ξ hξ).transitive _ h₁ _ hβ) h.1
  have hwf : CWF j e B r := fun S hS ⟨a₀, ha₀⟩ => by
    by_cases hex : ∃ α ∈ succ δ, ∃ a ∈ S, ⟨α, a⟩ₖ ∈ A
    · obtain ⟨α₀, hα₀, h₀⟩ := hex
      obtain ⟨α, ⟨-, ⟨hα, b, hb, hαb⟩, hmin⟩, -⟩ := exists_least_ordinal
        (fun α => α ∈ succ δ ∧ ∃ a ∈ S, ⟨α, a⟩ₖ ∈ A) (by clear * -; definability)
        ⟨α₀, hio α₀ hα₀, hα₀, h₀⟩
      have hmin' : ∀ β ∈ α, ∀ a ∈ S, ⟨β, a⟩ₖ ∉ A := fun β hβ a ha h =>
        hmin β hβ ⟨hθo.transitive _ hα _ hβ, a, ha, h⟩
      refine ⟨b, hb, fun y hy h => h.2 ((hcle b (hS b hb) y (hS y hy)).2 ⟨α, hα, hαb, fun β hβ =>
        hmin' β hβ y hy⟩)⟩
    · refine ⟨a₀, ha₀, fun y hy h => hex ?_⟩
      obtain ⟨α, hα, h', -⟩ := (hcle y (hS y hy) a₀ (hS a₀ ha₀)).1 h.1
      exact ⟨α, hα, y, hy, h'⟩
  -- the rank of `b` is at least its first index
  have key : ∀ α : Ordinal M, α.val ∈ succ δ → ∀ b ∈ (ω : M) ^ (ω : M), IsFirst A α.val b →
      α.val ⊆ ρ ‘ ⟨r, b⟩ₖ := by
    apply transfinite_induction (P := fun α => α ∈ succ δ → ∀ b ∈ (ω : M) ^ (ω : M), IsFirst A α b →
      α ⊆ ρ ‘ ⟨r, b⟩ₖ)
    · clear * -; definability
    intro α ih hα b hb hαb β hβ
    have hβθ := hθo.transitive _ hα _ hβ
    have hβo := hio β hβθ
    obtain ⟨a, ha, hβa⟩ := hA β hβθ
    have h₁ : β ⊆ ρ ‘ ⟨r, a⟩ₖ := ih (IsOrdinal.toOrdinal β) hβ hβθ a ha hβa
    have h₂ := (hρ r hr hwf b hb).2 a ha (hlt a ha b hb _ hα β hβ hβa hαb)
    have h₃ := (hρ r hr hwf b hb).1
    have hbo : IsOrdinal (ρ ‘ ⟨r, b⟩ₖ) := IsOrdinal.of_mem h₃
    have hao : IsOrdinal (ρ ‘ ⟨r, a⟩ₖ) := IsOrdinal.of_mem h₂
    rcases IsOrdinal.subset_iff.1 h₁ with h | h
    · rw [h]; exact h₂
    · exact hbo.transitive _ h₂ _ h
  obtain ⟨b, hb, hδb⟩ := hA δ (mem_succ_self δ)
  exact mem_irrefl _ (key (IsOrdinal.toOrdinal δ) (mem_succ_self δ) b hb hδb _ (hρ r hr hwf b hb).1)

end ADPlus
