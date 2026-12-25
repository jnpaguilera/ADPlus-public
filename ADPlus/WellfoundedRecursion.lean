import ADPlus.NormalMeasure
import ADPlus.Category
import ADPlus.DegreeSystemExists

/-!
# Wellfounded recursion for rules on total functions

`exists_wfRec`: recursion along a wellfounded relation `E` on a set `I`, for a rule that is given on
total functions and depends only on the values at the `E`-predecessors.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Parameters are elements of `M`, so they may be used in definitions. -/
lemma kelem_univ (a : M) : KElem (Set.univ : Set M) a := .of_mem trivial

/-- `p = ⟨j, y⟩` where `y = t(ρ(j))(j)` if this makes sense, and `y = y₀` otherwise. -/
def GlueAt (Y y₀ ρ t p : M) : Prop :=
  ((ρ ‘ (kpair.π₁ p) ∈ domain t ∧ (t ‘ (ρ ‘ (kpair.π₁ p))) ‘ (kpair.π₁ p) ∈ Y) ∧
      kpair.π₂ p = (t ‘ (ρ ‘ (kpair.π₁ p))) ‘ (kpair.π₁ p)) ∨
    (¬ (ρ ‘ (kpair.π₁ p) ∈ domain t ∧ (t ‘ (ρ ‘ (kpair.π₁ p))) ‘ (kpair.π₁ p) ∈ Y) ∧
      kpair.π₂ p = y₀)

lemma glueAt_kdefinable (Y y₀ ρ : M) : KDef₂ (Set.univ : Set M) (GlueAt Y y₀ ρ) := by
  have h₁ := kelem_univ Y; have h₂ := kelem_univ y₀; have h₃ := kelem_univ ρ
  unfold GlueAt; kdefinability

/-- Auxiliary for `exists_wfRec`: the total function on `I` whose value at `j` is `t(ρ(j))(j)` if
this makes sense, and `y₀` otherwise. -/
lemma exists_glue {I Y y₀ : M} (hy : y₀ ∈ Y) (ρ : M) : ∃ J : M → M, (ℒₛₑₜ-function₁ J) ∧
    (∀ t, J t ∈ Y ^ I) ∧ ∀ t, ∀ j ∈ I, ρ ‘ j ∈ domain t → (t ‘ (ρ ‘ j)) ‘ j ∈ Y →
      (J t) ‘ j = (t ‘ (ρ ‘ j)) ‘ j := by
  have hd : ℒₛₑₜ-relation (GlueAt Y y₀ ρ) := KDef.definable (glueAt_kdefinable Y y₀ ρ)
  have hex : ∀ t : M, ∃ z : M, ∀ p, p ∈ z ↔ p ∈ I ×ˢ Y ∧ GlueAt Y y₀ ρ t p := fun t =>
    separation_exists _ _ (by clear * - hd; definability)
  choose J hJ using hex
  have hJ' : ∀ t j y, ⟨j, y⟩ₖ ∈ J t ↔ (j ∈ I ∧ y ∈ Y) ∧
      (((ρ ‘ j ∈ domain t ∧ (t ‘ (ρ ‘ j)) ‘ j ∈ Y) ∧ y = (t ‘ (ρ ‘ j)) ‘ j) ∨
        (¬ (ρ ‘ j ∈ domain t ∧ (t ‘ (ρ ‘ j)) ‘ j ∈ Y) ∧ y = y₀)) := fun t j y => by
    rw [hJ, kpair_mem_iff, GlueAt, kpair.π₁_kpair, kpair.π₂_kpair]
  have hJf : ∀ t, J t ∈ Y ^ I := fun t => by
    refine mem_function.intro (fun p hp => ((hJ t p).1 hp).1) fun j hj => ?_
    by_cases h : ρ ‘ j ∈ domain t ∧ (t ‘ (ρ ‘ j)) ‘ j ∈ Y
    · refine ⟨_, (hJ' _ _ _).2 ⟨⟨hj, h.2⟩, .inl ⟨h, rfl⟩⟩, fun y hy => ?_⟩
      rcases ((hJ' _ _ _).1 hy).2 with h' | h'
      exacts [h'.2, absurd h h'.1]
    · refine ⟨_, (hJ' _ _ _).2 ⟨⟨hj, hy⟩, .inr ⟨h, rfl⟩⟩, fun y hy => ?_⟩
      rcases ((hJ' _ _ _).1 hy).2 with h' | h'
      exacts [absurd h'.1 h, h'.2]
  refine ⟨J, ?_, hJf, fun t j hj h₁ h₂ =>
    value_eq (hJf t) ((hJ' _ _ _).2 ⟨⟨hj, h₂⟩, .inl ⟨⟨h₁, h₂⟩, rfl⟩⟩)⟩
  have : ℒₛₑₜ-relation (fun z t : M => ∀ p, p ∈ z ↔ p ∈ I ×ˢ Y ∧ GlueAt Y y₀ ρ t p) := by
    clear * - hd; definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), hJ]
  exact Iff.rfl

/-- **Wellfounded recursion** for a rule that is given on total functions. -/
theorem exists_wfRec {I Y E : M} (hY : ∃ y, y ∈ Y) (hwf : WellFoundedOn I E) (G : M → M → M)
    (hG : ℒₛₑₜ-function₂ G) (hGY : ∀ i ∈ I, ∀ f ∈ Y ^ I, G i f ∈ Y)
    (hdep : ∀ i ∈ I, ∀ f ∈ Y ^ I, ∀ g ∈ Y ^ I, (∀ j ∈ I, ⟨j, i⟩ₖ ∈ E → f ‘ j = g ‘ j) →
      G i f = G i g) : ∃ f ∈ Y ^ I, ∀ i ∈ I, f ‘ i = G i f := by
  obtain ⟨y₀, hy⟩ := hY
  obtain ⟨ρ, hρ⟩ := exists_rank hwf
  obtain ⟨J, hJd, hJf, hJv⟩ := exists_glue (I := I) hy ρ
  have hex : ∀ t : M, ∃ z : M, ∀ p, p ∈ z ↔ p ∈ I ×ˢ Y ∧ kpair.π₂ p = G (kpair.π₁ p) (J t) :=
    fun t => separation_exists _ _ (by clear * - hJd hG; definability)
  choose F hF using hex
  have hFd : ℒₛₑₜ-function₁ F := by
    have : ℒₛₑₜ-relation (fun z t : M => ∀ p, p ∈ z ↔ p ∈ I ×ˢ Y ∧
        kpair.π₂ p = G (kpair.π₁ p) (J t)) := by clear * - hJd hG; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hF]
    exact Iff.rfl
  have hFf : ∀ t, F t ∈ Y ^ I := fun t => mem_function.intro (fun p hp => ((hF t p).1 hp).1)
    fun j hj => ⟨G j (J t), (hF _ _).2 ⟨kpair_mem_iff.2 ⟨hj, hGY j hj _ (hJf t)⟩, by simp⟩,
      fun y hy => by simpa using ((hF _ _).1 hy).2⟩
  have hFv : ∀ t, ∀ j ∈ I, (F t) ‘ j = G j (J t) := fun t j hj => value_eq (hFf t)
    ((hF _ _).2 ⟨kpair_mem_iff.2 ⟨hj, hGY j hj _ (hJf t)⟩, by simp⟩)
  obtain ⟨g, hgf, hgd, hgv⟩ := exists_isRec F hFd (α := range ρ) (hρ.isOrdinal_range hwf)
  have hρr : ∀ i ∈ I, ρ ‘ i ∈ range ρ := fun i hi =>
    value_mem (hρ.2.1 ▸ hρ.1.mem_function) hi
  have hgr : g ∈ range g ^ range ρ := hgd ▸ hgf.mem_function
  -- the value at `i` is computed at the stage `ρ(i)`
  have hval : ∀ i ∈ I, (J g) ‘ i = (g ‘ (ρ ‘ i)) ‘ i := fun i hi => by
    refine hJv g i hi (hgd.symm ▸ hρr i hi) ?_
    rw [hgv _ (hρr i hi)]; exact value_mem (hFf _) hi
  refine ⟨J g, hJf g, fun i hi => ?_⟩
  rw [hval i hi, hgv _ (hρr i hi), hFv _ i hi]
  refine hdep i hi _ (hJf _) _ (hJf _) fun j hj hji => ?_
  have hlt := hρ.lt hi hj hji
  have hsub : ρ ‘ i ⊆ range ρ := (hρ.isOrdinal_range hwf).transitive _ (hρr i hi)
  have hd : domain (g ↾ (ρ ‘ i)) = ρ ‘ i := by
    rw [domain_restrict_eq, hgd, inter_eq_right_of_subset hsub]
  have hv : (g ↾ (ρ ‘ i)) ‘ (ρ ‘ j) = g ‘ (ρ ‘ j) := value_restrict' hgr hsub hlt
  rw [hval j hj, hJv _ j hj (hd.symm ▸ hlt) ?_, hv]
  rw [hv, hgv _ (hρr j hj)]; exact value_mem (hFf _) hj

end ADPlus
