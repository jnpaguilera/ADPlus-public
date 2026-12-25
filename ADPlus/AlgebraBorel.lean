import ADPlus.DefinableAlgebra
import ADPlus.BooleanGraph
import ADPlus.DefinabilityCut

/-!
# Members of `IB p` are `∞`-Borel

`IB.isInfBorel`: every member of `IB p (ω ^ ω)` is `∞`-Borel in the official sense. The nodes of the
code are the members of `IB p (ω ^ ω)` themselves, which are wellordered by their least index. A
node `C` is true at `x` iff `x ∈ C`. Its children are the sets of smaller stage that are disjoint
from `C`, and its tests are the digits that no element of `C` has. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The first stage that contains `C`. -/
noncomputable def firstStage (p X C : M) : M :=
  the fun α => IsOrdinal α ∧ C ∈ stage p X α ∧ ∀ β ∈ α, C ∉ stage p X β

instance firstStage.kdefinable {K : Set M} : KFun₃ K (firstStage : M → M → M → M) :=
  KFun.the (P := fun v α => IsOrdinal α ∧ v 2 ∈ stage (v 0) (v 1) α ∧ ∀ β ∈ α, v 2 ∉ stage (v 0)
      (v 1) β)
    (by kdefinability)

instance firstStage.definable : ℒₛₑₜ-function₃[M] firstStage := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma firstStage_spec {p X C : M} (h : C ∈ IB p X) : IsOrdinal (firstStage p X C) ∧
    C ∈ stage p X (firstStage p X C) ∧ ∀ β ∈ firstStage p X C, C ∉ stage p X β := by
  obtain ⟨α, hα, hC⟩ := h
  obtain ⟨β, hβ, hu⟩ := exists_least_ordinal (fun α => C ∈ stage p X α) (by definability)
      ⟨α, hα, hC⟩
  have : firstStage p X C = β := the_eq hβ fun z hz => hu z hz
  rw [this]; exact hβ

lemma firstStage_subset {p X C α : M} (hα : IsOrdinal α) (h : C ∈ stage p X α)
    : firstStage p X C ⊆ α := by
  obtain ⟨h₁, -, h₂⟩ := firstStage_spec ⟨α, hα, h⟩
  rcases IsOrdinal.mem_trichotomy (α := firstStage p X C) (β := α) with h' | h' | h'
  · exact hα.transitive _ h'
  · rw [h']
  · exact absurd h (h₂ α h')

/-- **Members of `IB p` are `∞`-Borel.** -/
theorem IB.isInfBorel (hM : M ⊨ ZF) {p A : M} (hA : A ∈ IB p ((ω : M) ^ (ω : M))) :
    IsInfBorel ((ω : M) ^ (ω : M)) A := by
  let R : M := (ω : M) ^ (ω : M)
  obtain ⟨Q, hQ⟩ := separation_exists (℘ R) (fun C => C ∈ IB p R) (by clear * -; definability)
  have hQ' : ∀ C, C ∈ Q ↔ C ∈ IB p R := fun C => by
    rw [hQ]; exact ⟨fun h => h.2, fun h => ⟨mem_power_iff.2 (IB.sub h), h⟩⟩
  obtain ⟨Ch, hCh⟩ := separation_exists (Q ×ˢ Q)
      (fun z => firstStage p R (kpair.π₁ z) ∈ firstStage p R (kpair.π₂ z) ∧
    ∀ w ∈ kpair.π₁ z, w ∉ kpair.π₂ z) (by clear * -; definability)
  have hCh' : ∀ B C, ⟨B, C⟩ₖ ∈ Ch ↔ (B ∈ Q ∧ C ∈ Q) ∧ firstStage p R B ∈ firstStage p R C ∧
      ∀ w ∈ B, w ∉ C :=
    fun B C => by rw [hCh]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  obtain ⟨L, hL⟩ := separation_exists (Q ×ˢ ((ω : M) ×ˢ (ω : M))) (fun z => ∀ w ∈ kpair.π₁ z,
    w ‘ (kpair.π₁ (kpair.π₂ z)) ≠ kpair.π₂ (kpair.π₂ z)) (by clear * -; definability)
  have hL' : ∀ C n m, ⟨C, ⟨n, m⟩ₖ⟩ₖ ∈ L ↔ (C ∈ Q ∧ n ∈ (ω : M) ∧ m ∈ (ω : M)) ∧ ∀ w ∈ C,
      w ‘ n ≠ m :=
    fun C n m => by rw [hL]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hG : IsRelCode Q Ch L := by
    refine ⟨fun z hz => ((hCh z).1 hz).1, fun S hS hne => ?_, fun z hz => ((hL z).1 hz).1⟩
    obtain ⟨C, hC, hmin⟩ := exists_least_value (S := S) (firstStage p R)
        (by clear * -; definability)
      (fun C hC => (firstStage_spec ((hQ' C).1 (hS C hC))).1) hne
    exact ⟨C, hC, fun B hB h => hmin B hB ((hCh' _ _).1 h).2.1⟩
  refine isInfBorel_of_relCode hM (Q := Q) (C := Ch) (N := Q) (L := L) (r := A)
    (OD.wo fun C hC => IB.mem_OD ((hQ' C).1 hC)) hG ((hQ' A).2 hA) (IB.sub hA) fun x hx => ?_
  obtain ⟨E, hE⟩ := separation_exists Q (fun C => x ∈ C) (by definability)
  refine ⟨E, ⟨fun C hC => ((hE C).1 hC).1, fun C hC => ⟨fun _ => ?_, fun h => absurd hC h⟩⟩,
    by rw [hE]; exact ⟨fun h => ⟨(hQ' A).2 hA, h⟩, fun h => h.2⟩⟩
  rw [hE]
  constructor
  · rintro ⟨-, hxC⟩ (⟨B, hB, hBC⟩ | ⟨z, hz, hzL⟩)
    · exact ((hCh' _ _).1 hBC).2.2 x ((hE B).1 hB).2 hxC
    · obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hx z hz)
      exact ((hL' _ _ _).1 hzL).2 x hxC (value_eq hx hz)
  · intro h
    refine ⟨hC, ?_⟩
    by_contra hxC
    refine h ?_
    obtain ⟨hα, hCα, -⟩ := firstStage_spec ((hQ' C).1 hC)
    rcases ((mem_stage_iff hα).1 hCα).2.2 x hx hxC with ⟨β, hβ, B, hB, hxB, hd⟩ | ⟨n, hn, hd⟩
    · have hβo : IsOrdinal β := .of_mem hβ
      have hBQ := (hQ' B).2 ⟨β, hβo, hB⟩
      have h₁ := firstStage_subset hβo hB
      have h₂ := (firstStage_spec ⟨β, hβo, hB⟩).1
      refine .inl ⟨B, (hE B).2 ⟨hBQ, hxB⟩, (hCh' _ _).2 ⟨⟨hBQ, hC⟩, ?_, hd⟩⟩
      rcases IsOrdinal.subset_iff.1 h₁ with h' | h'
      · rw [h']; exact hβ
      · exact hα.transitive _ hβ _ h'
    · exact .inr ⟨⟨n, x ‘ n⟩ₖ, kpair_value_mem hx hn, (hL' _ _ _).2 ⟨⟨hC, hn, value_mem hx hn⟩, hd⟩⟩

end ADPlus
