import ADPlus.SmallSets

/-!
# Recursion along an ordinal, as a statement about sets

For a definable operation `F` and an ordinal `α` there is exactly one function `f` with domain `α`
such that `f(ξ) = F(f ↾ ξ)` for all `ξ < α`. Since `f` is unique, it is definable from the
parameters of `F` and from `α`, which is how this form is used.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `f` is the function with domain `α` defined by recursion with `F`. -/
def IsRec (F : M → M) (α f : M) : Prop := IsFunction f ∧ domain f = α ∧ ∀ ξ ∈ α, f ‘ ξ = F (f ↾ ξ)

/-- Functions with the same domain and the same values are equal. -/
lemma fun_ext_value {f g : M} (hf : IsFunction f) (hg : IsFunction g) (hd : domain f = domain g)
    (h : ∀ x ∈ domain f, f ‘ x = g ‘ x) : f = g := by
  have key : ∀ {f g : M}, IsFunction f → IsFunction g → domain f = domain g →
      (∀ x ∈ domain f, f ‘ x = g ‘ x) → f ⊆ g := fun {f g} hf hg hd h p hp => by
    obtain ⟨x, hx, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf.mem_function p hp)
    have h' := kpair_value_mem hg.mem_function (hd ▸ hx)
    rwa [← h x hx, value_eq hf.mem_function hp] at h'
  exact subset_antisymm (key hf hg hd h) (key hg hf hd.symm fun x hx => (h x (hd ▸ hx)).symm)

/-- Restrictions of functions with the same values are equal. -/
lemma restrict_ext {f g x : M} (hf : IsFunction f) (hg : IsFunction g) (hfx : x ⊆ domain f)
    (hgx : x ⊆ domain g) (h : ∀ y ∈ x, f ‘ y = g ‘ y) : f ↾ x = g ↾ x := by
  have key : ∀ {f g : M}, IsFunction f → IsFunction g → x ⊆ domain g →
      (∀ y ∈ x, f ‘ y = g ‘ y) → f ↾ x ⊆ g ↾ x := fun {f g} hf hg hgx h p hp => by
    obtain ⟨y, hy, z, -, rfl⟩ := mem_prod_iff.1
      (subset_prod_of_mem_function hf.mem_function p (restrict_subset f x p hp))
    obtain ⟨hp, hyx⟩ := kpair_mem_restrict_iff.1 hp
    have h' := kpair_value_mem hg.mem_function (hgx y hyx)
    rw [← h y hyx, value_eq hf.mem_function hp] at h'
    exact kpair_mem_restrict_iff.2 ⟨h', hyx⟩
  exact subset_antisymm (key hf hg hgx h) (key hg hf hfx fun y hy => (h y hy).symm)

theorem IsRec.unique {F : M → M} {α f g : M} (hα : IsOrdinal α) (hf : IsRec F α f)
    (hg : IsRec F α g) : f = g := by
  refine fun_ext_value hf.1 hg.1 (hf.2.1.trans hg.2.1.symm) fun x hx => ?_
  rw [hf.2.1] at hx
  obtain ⟨S, hS⟩ := separation_exists α (fun x => f ‘ x ≠ g ‘ x) (by clear * -; definability)
  by_contra hne
  obtain ⟨z, hz, hmin⟩ := exists_least_value (S := S) (fun x => x) (by definability)
    (fun x hx => IsOrdinal.of_mem ((hS x).1 hx).1) ⟨x, (hS x).2 ⟨hx, hne⟩⟩
  obtain ⟨hzα, hz⟩ := (hS z).1 hz
  have hsub := hα.transitive _ hzα
  refine hz ?_
  rw [hf.2.2 z hzα, hg.2.2 z hzα, restrict_ext hf.1 hg.1 (hf.2.1.symm ▸ hsub) (hg.2.1.symm ▸ hsub)
    fun y hy => ?_]
  by_contra hcon
  exact hmin y ((hS y).2 ⟨hsub y hy, hcon⟩) hy

theorem exists_isRec (F : M → M) (hF : ℒₛₑₜ-function₁ F) {α : M} (hα : IsOrdinal α) :
    ∃ f : M, IsRec F α f := by
  let G : M → M := Replacement.transfiniteRec F hF
  have hGd : ℒₛₑₜ-function₁ G := Replacement.transfiniteRec_definable _
  obtain ⟨Y, hY⟩ := replacement_exists α G hGd
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := α) (Y := Y) G hGd fun x hx => (hY _).2 ⟨x, hx, rfl⟩
  refine ⟨f, IsFunction.of_mem hf, domain_eq_of_mem_function hf, fun ξ hξ => ?_⟩
  have hξo : IsOrdinal ξ := .of_mem hξ
  rw [value_eq hf ((hfr _ _).2 ⟨hξ, rfl⟩)]
  refine (Replacement.transfiniteRec_spec F hF (IsOrdinal.toOrdinal ξ)).trans (congrArg F ?_)
  ext p
  simp only [repl_spec, IsOrdinal.toOrdinal_val]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact kpair_mem_restrict_iff.2 ⟨(hfr _ _).2 ⟨hα.transitive _ hξ _ hβ, rfl⟩, hβ⟩
  · intro hp
    obtain ⟨y, hy, z, -, rfl⟩ := mem_prod_iff.1
      (subset_prod_of_mem_function hf p (restrict_subset f ξ p hp))
    obtain ⟨hp, hyx⟩ := kpair_mem_restrict_iff.1 hp
    exact ⟨y, hyx, by rw [((hfr _ _).1 hp).2]⟩

end ADPlus
