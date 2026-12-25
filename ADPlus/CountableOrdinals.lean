import ADPlus.ConeOrdinals
import ADPlus.OrdinalDefinability

/-!
# Codes of countable ordinals

A real `w` codes a relation on `ω`. If the relation is wellfounded, `rk j w` is the range of its
rank function, a countable ordinal; otherwise `rk j w = ∅`. Every countable ordinal is of this form
(`exists_rk`).

Under `AD + DC_ℝ` there is no injective function from the countable ordinals into the power set of
`ω` (`IsDegSys.not_injective`). *Proof.* Let `o(x)` be the supremum of the countable ordinals coded
by reals reducible to `x`. If `i` is injective, then for each `n` the statement `n ∈ i(o(x))` is
decided on a cone. So `i(o(x))`, and hence `o(x)`, is constant on a cone; but `o(x)` exceeds every
given countable ordinal on a cone. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- `γ` is a countable ordinal: some function on `ω` takes all elements of `γ` as values. -/
def IsCtblOrd (γ : M) : Prop := IsOrdinal γ ∧ ∃ g : M, ∀ β ∈ γ, ∃ n ∈ (ω : M), g ‘ n = β

instance isCtblOrd_definable : ℒₛₑₜ-predicate[M] IsCtblOrd := by unfold IsCtblOrd; definability

instance : KDef₁ K (IsCtblOrd : M → Prop) := by unfold IsCtblOrd; kdefinability

/-- The relation on `ω` coded by the real `w`. -/
noncomputable def wrel (j w : M) : M :=
  {p ∈ (ω : M) ×ˢ (ω : M) ; w ‘ ((j ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p)) = 1}

lemma mem_wrel_iff {j w p : M} : p ∈ wrel j w ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    w ‘ ((j ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p)) = 1 := by simp only [wrel, mem_sep_iff]

lemma kpair_mem_wrel {j w n m : M} : ⟨n, m⟩ₖ ∈ wrel j w ↔ (n ∈ (ω : M) ∧ m ∈ (ω : M)) ∧
    w ‘ ((j ‘ n) ‘ m) = 1 := by simp [mem_wrel_iff]

instance : KFun₂ K (wrel : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun p j w : M => p ∈ (ω : M) ×ˢ (ω : M) ∧
      w ‘ ((j ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p)) = 1 := by kdefinability
  exact this.of_iff fun v => mem_wrel_iff

/-- A relation with a rank function is wellfounded. -/
lemma IsRankFunction.wf {X E ρ : M} (h : IsRankFunction X E ρ) : WellFoundedOn X E :=
    fun S hS hne => by
  obtain ⟨z, hz, hmin⟩ := exists_least_value (S := S) (fun x => ρ ‘ x) (by clear * -; definability)
    (fun x hx => (h.2.2 x (hS x hx)).1) hne
  exact ⟨z, hz, fun y hy hyz => hmin y hy (h.lt (hS z hz) (hS y hy) hyz)⟩

/-- The countable ordinal coded by the real `w`, or `∅`. -/
noncomputable def rk (j w : M) : M := the fun γ => ∃ ρ, IsRankFunction ω (wrel j w) ρ ∧ γ = range ρ

instance rk_kdefinable : KFun₂ K (rk : M → M → M) :=
  KFun.the (P := fun v γ => ∃ ρ, IsRankFunction ω (wrel (v 0) (v 1)) ρ ∧ γ = range ρ)
      (by kdefinability)

instance rk_definable : ℒₛₑₜ-function₂[M] rk := KDef.definable (rk_kdefinable (K := (∅ : Set M)))

lemma rk_eq {j w ρ : M} (h : IsRankFunction ω (wrel j w) ρ) : rk j w = range ρ :=
  the_eq ⟨ρ, h, rfl⟩ (by
    rintro z ⟨ρ', h', rfl⟩
    rw [fun_ext_value h'.1 h.1 (h'.2.1.trans h.2.1.symm) fun x hx =>
      h'.eq h.wf h (subset_refl _) (fun _ _ _ => Iff.rfl) x (h'.2.1 ▸ hx)])

lemma rk_of_not {j w : M} (h : ¬ ∃ ρ, IsRankFunction ω (wrel j w) ρ) : rk j w = ∅ := by
  unfold rk the
  rw [dite_eq_right]
  rintro ⟨γ, ⟨ρ, hρ, -⟩, -⟩
  exact h ⟨ρ, hρ⟩

lemma isCtblOrd_empty : IsCtblOrd (∅ : M) := ⟨.empty, ∅, fun β hβ => absurd hβ (by simp)⟩

/-- The ordinals coded by reals are countable. -/
lemma rk_ctbl (j w : M) : IsCtblOrd (rk j w) := by
  by_cases h : ∃ ρ, IsRankFunction ω (wrel j w) ρ
  · obtain ⟨ρ, hρ⟩ := h
    rw [rk_eq hρ]
    refine ⟨hρ.isOrdinal_range hρ.wf, ρ, fun β hβ => ?_⟩
    obtain ⟨n, hn⟩ := mem_range_iff.1 hβ
    have hf : ρ ∈ range ρ ^ (ω : M) := hρ.2.1 ▸ hρ.1.mem_function
    exact ⟨n, (mem_of_mem_functions hf hn).1, value_eq hf hn⟩
  · rw [rk_of_not h]; exact isCtblOrd_empty

/-- **Every countable ordinal is coded by a real.** -/
theorem exists_rk {j γ : M} (hj : IsCoding j) (hγ : IsCtblOrd γ) :
    ∃ w ∈ (ω : M) ^ (ω : M), rk j w = γ := by
  classical
  obtain ⟨ho, g, hg⟩ := hγ
  -- a real coding a given relation on `ω`
  have key : ∀ E : M, (∀ p ∈ E, p ∈ (ω : M) ×ˢ (ω : M)) → ∃ w ∈ (ω : M) ^ (ω : M), wrel j w = E :=
      by
    intro E hE
    obtain ⟨w, hw, hwr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
      (fun k => if ∃ n ∈ (ω : M), ∃ m ∈ (ω : M), k = (j ‘ n) ‘ m ∧ ⟨n, m⟩ₖ ∈ E then 1 else 0) (by
        change ℒₛₑₜ-relation (fun y k : M => y = if ∃ n ∈ (ω : M), ∃ m ∈ (ω : M),
          k = (j ‘ n) ‘ m ∧ ⟨n, m⟩ₖ ∈ E then 1 else 0)
        simp only [eq_ite_iff]; clear * -; definability) fun _ _ => by split_ifs <;> simp
    refine ⟨w, hw, ?_⟩
    have hv : ∀ n ∈ (ω : M), ∀ m ∈ (ω : M), (w ‘ ((j ‘ n) ‘ m) = 1 ↔ ⟨n, m⟩ₖ ∈ E) :=
        fun n hn m hm => by
      have hk : (j ‘ n) ‘ m ∈ (ω : M) := value_mem (value_mem hj.1 hn) hm
      rw [value_eq hw ((hwr _ _).2 ⟨hk, rfl⟩)]
      constructor
      · intro h
        split_ifs at h with h'
        · obtain ⟨n', hn', m', hm', he, h'⟩ := h'
          obtain ⟨rfl, rfl⟩ := hj.2 n hn n' hn' m hm m' hm' he
          exact h'
        · exact absurd h.symm FFL.FirstOrder.SetTheory.one_ne_zero
      · intro h; rw [ite_eq_left ⟨n, hn, m, hm, rfl, h⟩]
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (mem_wrel_iff.1 hp).1
      exact (hv n hn m hm).1 (kpair_mem_wrel.1 hp).2
    · intro hp
      obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (hE p hp)
      exact kpair_mem_wrel.2 ⟨⟨hn, hm⟩, (hv n hn m hm).2 hp⟩
  by_cases h0 : ∃ β, β ∈ γ
  · obtain ⟨β₀, hβ₀⟩ := h0
    -- a surjection with values in `γ`
    obtain ⟨g', hg', hgr⟩ := exists_graph (X := (ω : M)) (Y := γ)
        (fun n => if g ‘ n ∈ γ then g ‘ n else β₀)
      (by
        change ℒₛₑₜ-relation (fun y n : M => y = if g ‘ n ∈ γ then g ‘ n else β₀)
        simp only [eq_ite_iff]; clear * -; definability) fun n _ => by split_ifs <;> assumption
    have hs : ∀ β ∈ γ, ∃ n ∈ (ω : M), g' ‘ n = β := fun β hβ => by
      obtain ⟨n, hn, rfl⟩ := hg β hβ
      exact ⟨n, hn, value_eq hg' ((hgr _ _).2 ⟨hn, by rw [ite_eq_left hβ]⟩)⟩
    obtain ⟨E, hE⟩ := separation_exists ((ω : M) ×ˢ (ω : M))
      (fun p => g' ‘ (kpair.π₁ p) ∈ g' ‘ (kpair.π₂ p)) (by clear * -; definability)
    obtain ⟨w, hw, rfl⟩ := key E fun p hp => ((hE p).1 hp).1
    obtain ⟨hr, -⟩ := surj_isRank ho hg' hs (E := wrel j w) fun y x => by
      rw [hE, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    refine ⟨w, hw, (rk_eq hr).trans ?_⟩
    ext β
    rw [mem_range_iff]
    constructor
    · rintro ⟨n, hn⟩; exact (mem_of_mem_functions hg' hn).2
    · intro hβ
      obtain ⟨n, hn, rfl⟩ := hs β hβ
      exact ⟨n, kpair_value_mem hg' hn⟩
  · -- the empty ordinal is coded by a relation without rank function
    obtain ⟨w, hw, hE⟩ := key ((ω : M) ×ˢ (ω : M)) fun _ h => h
    refine ⟨w, hw, ?_⟩
    rw [rk_of_not]
    · exact subset_antisymm (by simp) fun β hβ => absurd ⟨β, hβ⟩ h0
    · rintro ⟨ρ, hρ⟩
      have := hρ.lt zero_mem_ω zero_mem_ω (by rw [hE]; simp)
      exact mem_irrefl _ this

end ADPlus
