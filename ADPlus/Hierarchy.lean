import ADPlus.InnerModel

/-!
# The cumulative hierarchy

`cum α` is the level `V_α` of the cumulative hierarchy of `M`, for ordinals `α` of `M`. Every
element of `M` belongs to some level (`exists_mem_cum`), and Collection holds in `M`
(`exists_collection`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Recursion data for `V_α = {z : z ⊆ V_β for some β < α}`. -/
def cumBlueprint : Recursion.Blueprint 0 where
  graph := f“u f. ∀ z, z ∈ u ↔ ∃ y ∈ !range.dfn f, z ⊆ y”

/-- `⋃ {𝒫(y) : y ∈ ran f}` -/
noncomputable def cumMap (f : M) : M := ⋃ˢ (repl (fun y ↦ ℘ y) (by definability) (range f))

lemma mem_cumMap_iff {f z : M} : z ∈ cumMap f ↔ ∃ y ∈ range f, z ⊆ y := by
  simp only [cumMap, mem_sUnion_iff, repl_spec]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩; exact ⟨y, hy, mem_power_iff.1 hz⟩
  · rintro ⟨y, hy, hz⟩; exact ⟨_, ⟨y, hy, rfl⟩, mem_power_iff.2 hz⟩

noncomputable def cumConstruction : Recursion.Construction M cumBlueprint where
  map _ f := cumMap f
  map_defined := ⟨fun v ↦ by simp [cumBlueprint, mem_ext_iff (x := v 0), mem_cumMap_iff]⟩

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def cum (α : M) : M := cumConstruction.result ![] α

lemma cum_defined : ℒₛₑₜ-function₁[M] cum via cumBlueprint.result_dfn :=
  ⟨fun v => by
    have := (cumConstruction (M := M)).result_defined.iff v
    rw [this]
    simp [cum, Matrix.empty_eq]⟩

instance cum_definable : ℒₛₑₜ-function₁[M] cum := cum_defined.to_definable

/-- `z ∈ V_α` if and only if `z ⊆ V_β` for some `β < α`. -/
lemma mem_cum_iff {α z : M} (hα : IsOrdinal α) : z ∈ cum α ↔ ∃ β ∈ α, z ⊆ cum β := by
  obtain ⟨f, hf, hlh, hmem⟩ := cumConstruction.result_spec_of_isOrdinal ![] α
  have hval : cum α = cumMap (f ↾ α) :=
    (hf.2 α (by rw [hlh]; exact mem_succ_self α) _).1 hmem
  rw [hval, mem_cumMap_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨β, hβ⟩ := mem_range_iff.1 hy
    obtain ⟨hβf, hβα⟩ := kpair_mem_restrict_iff.1 hβ
    exact ⟨β, hβα, by rwa [cum, ← cumConstruction.result_eq_of_mem ![] β hf hβf]⟩
  · rintro ⟨β, hβ, hz⟩
    have hdom : β ∈ domain f := by
      rw [hf.1.domain_eq, hlh]; exact mem_succ_iff.2 (.inr hβ)
    obtain ⟨y, hy⟩ := mem_domain_iff.1 hdom
    refine ⟨y, mem_range_iff.2 ⟨β, kpair_mem_restrict_iff.2 ⟨hy, hβ⟩⟩, ?_⟩
    rwa [cumConstruction.result_eq_of_mem ![] β hf hy]

attribute [irreducible] cum

lemma cum_mono {α β : M} (hβ : IsOrdinal β) (h : α ⊆ β) (hα : IsOrdinal α) : cum α ⊆ cum β :=
  fun _ hz => by
    obtain ⟨γ, hγ, hz⟩ := (mem_cum_iff hα).1 hz
    exact (mem_cum_iff hβ).2 ⟨γ, h γ hγ, hz⟩

/-- `V_α` is transitive and closed under subsets. -/
lemma cum_transitive {α x y : M} (hα : IsOrdinal α) (hx : x ∈ cum α) (hy : y ∈ x) : y ∈ cum α := by
  obtain ⟨β, hβ, hx⟩ := (mem_cum_iff hα).1 hx
  exact cum_mono hα (hα.transitive _ hβ) (.of_mem hβ) _ (hx y hy)

lemma subset_mem_cum {α x y : M} (hα : IsOrdinal α) (hx : x ∈ cum α) (hy : y ⊆ x) : y ∈ cum α := by
  obtain ⟨β, hβ, hx⟩ := (mem_cum_iff hα).1 hx
  exact (mem_cum_iff hα).2 ⟨β, hβ, fun z hz => hx z (hy z hz)⟩

lemma cum_mem_cum {α β : M} (hα : IsOrdinal α) (hβ : β ∈ α) : cum β ∈ cum α :=
  (mem_cum_iff hα).2 ⟨β, hβ, fun _ h => h⟩

/-- An ordinal is a subset of its own level. -/
lemma ordinal_subset_cum {α : M} (hα : IsOrdinal α) : α ⊆ cum α := by
  suffices h : ∀ α : Ordinal M, α.val ⊆ cum α.val from h (IsOrdinal.toOrdinal α)
  refine transfinite_induction (P := fun α : M => α ⊆ cum α) (by definability) fun α ih β hβ => ?_
  have hβo : IsOrdinal β := .of_mem hβ
  exact (mem_cum_iff α.ordinal).2 ⟨β, hβ, ih (IsOrdinal.toOrdinal β) hβ⟩

/-- If every `e ∈ P` has an ordinal with a property that persists upwards, one ordinal works for
all. -/
lemma exists_ordinal_bound (P : M) (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q)
    (hmono : ∀ e α β : M, IsOrdinal α → IsOrdinal β → α ⊆ β → Q e α → Q e β)
    (h : ∀ e ∈ P, ∃ α, IsOrdinal α ∧ Q e α) : ∃ σ : M, IsOrdinal σ ∧ ∀ e ∈ P, Q e σ := by
  have huniq : ∀ e ∈ P, ∃! α, IsOrdinal α ∧ Q e α ∧ ∀ β ∈ α, ¬ Q e β := fun e he =>
    exists_least_ordinal (Q e) (by definability) (h e he)
  obtain ⟨Z, hZ⟩ := replacement_rel_exists_of_mem_existsUnique P _ huniq (by definability)
  have hσ : IsOrdinal (⋃ˢ Z) := IsOrdinal.sUnion fun α hα => by
    obtain ⟨e, -, hα, -⟩ := (hZ α).1 hα
    exact hα
  refine ⟨⋃ˢ Z, hσ, fun e he => ?_⟩
  obtain ⟨α, hα, -⟩ := huniq e he
  exact hmono e α _ hα.1 hσ (subset_sUnion_of_mem ((hZ α).2 ⟨e, he, hα⟩)) hα.2.1

/-- **Every set belongs to the hierarchy.** -/
theorem exists_mem_cum (x : M) : ∃ α : M, IsOrdinal α ∧ x ∈ cum α := by
  by_contra hx
  obtain ⟨S, hS⟩ := separation_exists (tcl x) (fun y => ¬ ∃ α : M, IsOrdinal α ∧ y ∈ cum α)
    (by definability)
  have : IsNonempty S := ⟨x, (hS x).2 ⟨TransitiveClosure.self_subset_transClosure x (by simp), hx⟩⟩
  obtain ⟨y, hy, hmin⟩ := SetTheory.foundation S
  obtain ⟨hyT, hy⟩ := (hS y).1 hy
  have hz : ∀ z ∈ y, ∃ α : M, IsOrdinal α ∧ z ∈ cum α := fun z hz => by
    by_contra hcon
    exact hmin z ((hS z).2
      ⟨TransitiveClosure.isTransitive_transClosure.transitive y hyT z hz, hcon⟩) hz
  obtain ⟨σ, hσ, h⟩ := exists_ordinal_bound y (fun z α => z ∈ cum α) (by definability)
    (fun z α β hα hβ h hz => cum_mono hβ h hα z hz) hz
  exact hy ⟨succ σ, hσ.succ, (mem_cum_iff hσ.succ).2 ⟨σ, mem_succ_self σ, h⟩⟩

/-- **Collection**: if every `e ∈ P` has some `x` with `Ψ e x`, one level of the hierarchy contains
such an `x` for each `e`. -/
theorem exists_collection (P : M) (Ψ : M → M → Prop) (hΨ : ℒₛₑₜ-relation Ψ)
    (h : ∀ e ∈ P, ∃ x, Ψ e x) : ∃ Y : M, ∀ e ∈ P, ∃ x ∈ Y, Ψ e x := by
  obtain ⟨σ, -, h⟩ := exists_ordinal_bound P (fun e α => ∃ x ∈ cum α, Ψ e x) (by definability)
    (fun e α β hα hβ h ⟨x, hx, hex⟩ => ⟨x, cum_mono hβ h hα x hx, hex⟩) fun e he => by
      obtain ⟨x, hx⟩ := h e he
      obtain ⟨α, hα, hxα⟩ := exists_mem_cum x
      exact ⟨α, hα, x, hxα, hx⟩
  exact ⟨cum σ, h⟩

end ADPlus
