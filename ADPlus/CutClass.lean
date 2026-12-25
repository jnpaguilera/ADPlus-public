import ADPlus.OpClosed
import ADPlus.KDefProject
import ADPlus.WadgeCalculus
import ADPlus.LocalCodes

/-!
# Classes of sets definable from ordinals and reals

A *cut class* is a definable class `K` that is closed under definability (`IsDefClosed`), and
contains all ordinals, all reals, a coding of sequences of reals by reals, and an enumeration of the
countable set used to code continuous functions. The class of all sets that are definable from
ordinals, reals and a fixed set `A` is the example of interest.

If `D` and all members of its transitive closure belong to `K`, then `L(D, ℝ) ⊆ K`
(`IsCutClass.lreal`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-! ### More instances -/

instance : KDef₁ K (Cont : M → Prop) := by unfold Cont; kdefinability

instance : KDef₂ K (WLE : M → M → Prop) := by
  have : KDef₂ K (fun A B : M => ∃ f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), Cont f ∧
      ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ f ‘ x ∈ B) := by kdefinability
  exact this.of_iff fun v => wadgeLE_iff

instance : KDef₂ K (WLT : M → M → Prop) := by unfold WLT; kdefinability

instance : KDef₃ K (IsRankFunction : M → M → M → Prop) := by
  unfold IsRankFunction
  refine .and ?_ (.and ?_ (.all (.imp ?_ (.and ?_ (.all (.iff ?_ ?_)))))) <;> kdefinability

instance : KDef₁ K (IsWRk : M → Prop) := by
  have : KDef₁ K (fun ρ : M => ∃ E, (∀ A B, ⟨A, B⟩ₖ ∈ E ↔ (A ⊆ (ω : M) ^ (ω : M) ∧
      B ⊆ (ω : M) ^ (ω : M)) ∧ WLT A B) ∧ IsRankFunction (℘ ((ω : M) ^ (ω : M))) E ρ) := by
    refine .exs (.and (.all (.all (.iff ?_ ?_))) ?_) <;> kdefinability
  refine this.of_iff fun v => ⟨fun h => ?_, fun ⟨E, hE, h⟩ => (isWadgeRankFunction_iff hE).2 h⟩
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  exact ⟨E, hE, (isWadgeRankFunction_iff hE).1 h⟩

/-- `K` is definable, closed under definability, and contains the ordinals, the reals and the
codings. -/
structure IsCutClass (K : Set M) : Prop where
  closed : IsDefClosed K
  definable : ℒₛₑₜ-predicate (fun x => x ∈ K)
  ord : ∀ α : M, IsOrdinal α → α ∈ K
  real : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K
  coding : ∃ j ∈ K, IsCoding j
  enum : ∃ e ∈ K, IsEnum e (modSet : M)

namespace IsCutClass

variable (hK : IsCutClass K)

include hK

/-- Every element with a definition from parameters in `K` belongs to `K`. -/
lemma mem_of_elem {c : M} (h : KElem K c) : c ∈ K := hK.closed.mem_of_unique h.out rfl fun _ h => h

/-- The restriction to a set `X ∈ K` of a function definable from parameters in `K` belongs to `K`.
-/
lemma exists_graph {X : M} (hX : X ∈ K) (F : M → M) (hF : KFun₁ K F) :
    ∃ f ∈ K, IsFunction f ∧ domain f = X ∧ ∀ x ∈ X, f ‘ x = F x := by
  obtain ⟨Y, hY⟩ := replacement_exists X F hF.definable
  obtain ⟨f, hf, hfr⟩ := ADPlus.exists_graph (X := X) (Y := Y) F hF.definable
    fun x hx => (hY _).2 ⟨x, hx, rfl⟩
  have hp : ∀ p, p ∈ f ↔ ∃ x y, x ∈ X ∧ y = F x ∧ p = ⟨x, y⟩ₖ := fun p => by
    constructor
    · intro hp
      obtain ⟨x, hx, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf p hp)
      exact ⟨x, y, hx, ((hfr _ _).1 hp).2, rfl⟩
    · rintro ⟨x, y, hx, hy, rfl⟩; exact (hfr _ _).2 ⟨hx, hy⟩
  refine ⟨f, ?_, IsFunction.of_mem hf, domain_eq_of_mem_function hf, fun x hx =>
    value_eq hf ((hfr _ _).2 ⟨hx, rfl⟩)⟩
  refine hK.closed.mem_of_unique (P := fun f => ∀ p, p ∈ f ↔ ∃ x y, x ∈ X ∧ y = F x ∧ p = ⟨x, y⟩ₖ)
    ?_ hp fun f' h' => by ext p; rw [h' p, hp p]
  kdefinability

lemma reals_mem : (ω : M) ^ (ω : M) ∈ K := hK.mem_of_elem (by kdefinability)

end IsCutClass

end ADPlus
