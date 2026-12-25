import ADPlus.CodeAbsoluteness
import ADPlus.Cut

/-!
# The definability cut is a cardinal

If all members of the transitive closure of `D` belong to the cut class `K`, then `L(D, ℝ) ⊆ K`
(`IsCutClass.inLReal_mem`). With part (3) of the localization lemma, applied in `L(π, ℝ)` for a map
`π ∈ K` of the reals onto an ordinal `γ < lam`, it follows that every subset of `γ × γ` belongs to
`K`. A map of `γ` onto `lam` would be the rank function of such a subset, so that `K` would contain
a map of the reals onto `lam`. Hence `lam` is a cardinal (`IsCut.isInfCard`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory TransitiveClosure
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

lemma level_eq_result (B α : M) : level B α = levelConstruction.result ![B] α :=
    by unfold level; rfl

instance : KFun₂ K (level : M → M → M) := by
  have h := KDef.of_defined (K := K) (levelConstruction (M := M)).result_defined
  refine (h.retraction (n := 3) ![0, 2, 1]).of_iff fun v => ?_
  simp [level_eq_result, Matrix.vec_single_eq_const]

/-- `x`, its members, their members and so on all belong to `K`. -/
def HerK (K : Set M) (x : M) : Prop := ∀ t ∈ tcl x, t ∈ K

namespace HerK

lemma mem {x : M} (h : HerK K x) : x ∈ K := h x (self_subset_transClosure x (by simp))

lemma of_mem {x y : M} (h : HerK K x) (hy : y ∈ x) : HerK K y := fun t ht => by
  refine h t (transClosure_subset (fun z hz => ?_) isTransitive_transClosure t ht)
  obtain rfl := mem_singleton_iff.1 hz
  exact isTransitive_transClosure.transitive x (self_subset_transClosure x (by simp)) z hy

lemma of_forall_mem {z : M} (hz : z ∈ K) (h : ∀ x ∈ z, HerK K x) : HerK K z := by
  obtain ⟨T, hT⟩ := replacement_exists z tcl (by definability)
  have htr : IsTransitive (insert z (⋃ˢ T)) := ⟨fun a ha b hb => by
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_insert.2 (.inr (mem_sUnion_iff.2
        ⟨_, (hT _).2 ⟨b, hb, rfl⟩, self_subset_transClosure b (by simp)⟩))
    · obtain ⟨c, hc, hac⟩ := mem_sUnion_iff.1 ha
      obtain ⟨x, hx, rfl⟩ := (hT c).1 hc
      exact mem_insert.2 (.inr (mem_sUnion_iff.2
        ⟨_, hc, isTransitive_transClosure.transitive a hac b hb⟩))⟩
  intro t ht
  rcases mem_insert.1 (transClosure_subset (by simp) htr t ht) with rfl | ht
  · exact hz
  · obtain ⟨c, hc, htc⟩ := mem_sUnion_iff.1 ht
    obtain ⟨x, hx, rfl⟩ := (hT c).1 hc
    exact h x hx t htc

end HerK

namespace IsCutClass

variable (hK : IsCutClass K)

include hK

lemma herK_ordinal {α : M} (hα : IsOrdinal α) : HerK K α := fun t ht => by
  have h := transClosure_subset (x := ({α} : M)) (y := succ α)
    (fun z hz => by rw [mem_singleton_iff.1 hz]; exact mem_succ_self α) hα.succ.toIsTransitive t ht
  exact hK.ord t (.of_mem (h := hα.succ) h)

lemma herK_doubleton {a b : M} (ha : HerK K a) (hb : HerK K b) : HerK K (doubleton a b) := by
  have := ha.mem
  have := hb.mem
  exact .of_forall_mem (hK.mem_of_elem (by kdefinability)) fun w hw => by
    rcases mem_doubleton_iff.1 hw with rfl | rfl <;> assumption

lemma herK_kpair {a b : M} (ha : HerK K a) (hb : HerK K b) : HerK K ⟨a, b⟩ₖ := by
  rw [kpair_eq_doubleton]
  exact hK.herK_doubleton (hK.herK_doubleton ha ha) (hK.herK_doubleton ha hb)

/-- A function in `K` between sets with hereditary members in `K`. -/
lemma herK_function {f X Y : M} (hf : f ∈ Y ^ X) (hfK : f ∈ K) (hX : ∀ x ∈ X, HerK K x)
    (hY : ∀ y ∈ Y, HerK K y) : HerK K f := .of_forall_mem hfK fun p hp => by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf p hp)
  exact hK.herK_kpair (hX x hx) (hY y hy)

lemma herK_real {x : M} (hx : x ∈ (ω : M) ^ (ω : M)) : HerK K x :=
  hK.herK_function hx (hK.real x hx) (fun _ hn => hK.herK_ordinal (.nat hn))
    fun _ hn => hK.herK_ordinal (.nat hn)

/-- **`L(D, ℝ)` is contained in every cut class containing `D` hereditarily.** -/
theorem inLReal_mem {D : M} (hD : HerK K D) {x : M} (hx : InLReal D ((ω : M) ^ (ω : M)) x) :
    x ∈ K := by
  obtain ⟨α, hα, hx⟩ := inLReal_iff.1 hx
  have hDK := hD.mem
  have hRK := hK.reals_mem
  -- the bottom level
  have hB : ∀ t ∈ transClosure ({D, (ω : M) ^ (ω : M)} : M), t ∈ K := by
    have hp : HerK K (doubleton D ((ω : M) ^ (ω : M))) := hK.herK_doubleton hD
      (.of_forall_mem hRK fun _ h => hK.herK_real h)
    intro t ht
    refine hp t (transClosure_subset (fun z hz => ?_) isTransitive_transClosure t ht)
    refine isTransitive_transClosure.transitive _ (self_subset_transClosure _
      (mem_singleton_iff.2 rfl)) z ?_
    rcases (by simpa using hz : z = D ∨ z = (ω : M) ^ (ω : M)) with rfl | rfl
    · exact mem_doubleton_iff.2 (.inl rfl)
    · exact mem_doubleton_iff.2 (.inr rfl)
  have hBK : transClosure ({D, (ω : M) ^ (ω : M)} : M) ∈ K := by
    have : transClosure (doubleton D ((ω : M) ^ (ω : M))) ∈ K := hK.mem_of_elem (by kdefinability)
    rwa [show doubleton D ((ω : M) ^ (ω : M)) = ({D, (ω : M) ^ (ω : M)} : M) from by
      ext z; simp] at this
  generalize transClosure ({D, (ω : M) ^ (ω : M)} : M) = B at hB hBK hx
  have hKd := hK.definable
  suffices h : ∀ α : Ordinal M, ∀ x ∈ level B α.val, x ∈ K from h (IsOrdinal.toOrdinal α) x hx
  refine transfinite_induction (P := fun α => ∀ x ∈ level B α, x ∈ K)
    (by clear * - hKd; definability) fun α ih x hx => ?_
  rcases (mem_level_iff α.ordinal).1 hx with hx | ⟨β, hβ, hx⟩
  · exact hB x hx
  · have hβo : IsOrdinal β := IsOrdinal.of_mem hβ
    have hβK := hK.ord β hβo
    have hlK : level B β ∈ K := hK.mem_of_elem (by kdefinability)
    have hs : ∀ y ∈ succ (level B β), y ∈ K := fun y hy => by
      rcases mem_succ_iff.1 hy with rfl | hy
      · exact hlK
      · exact ih (IsOrdinal.toOrdinal β) hβ y hy
    obtain ⟨u, hu, v, hv, h⟩ := mem_step_iff.1 hx
    exact hK.closed.op (hs u hu) (hs v hv) h

end IsCutClass

namespace IsCut

variable {ρ lam : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
  (hDC : DCReal M)

include h hK hM hAD

/-- `ω < lam`. -/
lemma omega_mem : (ω : M) ∈ lam := by
  obtain ⟨π, hπK, -, -, hv⟩ := hK.exists_graph hK.reals_mem (fun x => x ‘ 0) (by kdefinability)
  refine h.lt_of_surj hK hM hAD IsOrdinal.ω hπK fun n hn => ?_
  obtain ⟨z, hz, hzr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n) (by definability)
    fun _ _ => hn
  exact ⟨z, hz, by rw [hv z hz, value_eq hz ((hzr _ _).2 ⟨zero_mem_ω, rfl⟩)]⟩

include hDC

/-- Every nonzero ordinal below `lam` is an image of the reals under an element of `K`. -/
theorem exists_surj {β : M} (hβ : β ∈ lam) (h0 : (0 : M) ∈ β) :
    ∃ π ∈ K, Onto π ((ω : M) ^ (ω : M)) β := by
  classical
  obtain ⟨π, hπK, hπ, hs⟩ := h.exists_surj_succ hK hM hAD hDC hβ
  have hβK := hK.ord β (.of_mem (h := h.ord) hβ)
  let F : M → M := fun x => if π ‘ x ∈ β then π ‘ x else 0
  have hFd : KFun₁ K F := by
    have : KDef₂ K fun y x : M => (π ‘ x ∈ β ∧ y = π ‘ x) ∨ (π ‘ x ∉ β ∧ y = 0) := by kdefinability
    refine this.of_iff fun v => ?_
    simp only [F, eq_ite_iff]
    exact Iff.rfl
  obtain ⟨π', hπK', hf, hd, hv⟩ := hK.exists_graph hK.reals_mem F hFd
  refine ⟨π', hπK', mem_function_of_values hf hd fun x hx => ?_, fun ξ hξ => ?_⟩
  · rw [hv x hx]; simp only [F]; split_ifs with h; exacts [h, h0]
  · obtain ⟨x, hx, rfl⟩ := hs ξ (mem_succ_iff.2 (.inr hξ))
    exact ⟨x, hx, by rw [hv x hx]; simp only [F, hξ, ite_true]⟩

/-- **Every subset of `γ × γ` belongs to `K`**, for `γ < lam`. -/
theorem subset_prod_mem {γ W : M} (hγ : γ ∈ lam) (hW : W ⊆ γ ×ˢ γ) : W ∈ K := by
  have hγo : IsOrdinal γ := .of_mem (h := h.ord) hγ
  obtain ⟨π, hπK, hπ, hs⟩ := h.exists_surj_succ hK hM hAD hDC hγ
  -- work in `N = L(π, ℝ)`
  let R : M := (ω : M) ^ (ω : M)
  have hπH : HerK K π := hK.herK_function hπ hπK (fun _ hx => hK.herK_real hx)
    fun ξ hξ => hK.herK_ordinal (.of_mem (h := hγo.succ) hξ)
  suffices hN : InLReal π R W from hK.inLReal_mem hπH hN
  let π' : LReal π R := ⟨π, inLReal_left π R⟩
  let γ' : LReal π R := ⟨γ, inLReal_ordinal π R hγo⟩
  have : IsTransClass {x : M | InLReal π R x} := ⟨InLReal.of_mem⟩
  have : Nonempty (LReal π R) := ⟨π'⟩
  have := ToFoundation.models_ZF (LReal.models_ZF hM π R)
  have hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ {x : M | InLReal π R x} := fun x hx =>
    (inLReal_right π R).of_mem hx
  have hγ'o : IsOrdinal γ' := Inner.isOrdinal_val_iff.1 hγo
  have hri : IsRealImage γ' := by
    refine ⟨π', Inner.isFunction_val.2 (IsFunction.of_mem hπ), Inner.subset_iff.2 ?_,
      Inner.subset_iff.2 ?_⟩
    · rw [Inner.val_domain, Inner.val_reals hreal, domain_eq_of_mem_function hπ]
    · intro ξ hξ
      rw [Inner.val_range]
      obtain ⟨x, hx, rfl⟩ := hs ξ (mem_succ_iff.2 (.inr hξ))
      exact mem_range_of_kpair_mem (kpair_value_mem hπ hx)
  exact Inner.subset_mem_of_small hM hAD hreal (X := γ' ×ˢ γ')
      ((WO.ordinal hγ'o).prod (.ordinal hγ'o))
    (hri.prod hri) (by rwa [Inner.val_prod])

/-- **The cut is a cardinal**: no smaller ordinal can be mapped onto it. -/
theorem not_surj {γ g : M} (hγ : γ ∈ lam) : ¬ Onto g γ lam := by
  rintro ⟨hg, hgs⟩
  have hγo : IsOrdinal γ := .of_mem (h := h.ord) hγ
  obtain ⟨W, hW⟩ := separation_exists (γ ×ˢ γ) (fun p => g ‘ (kpair.π₁ p) ∈ g ‘ (kpair.π₂ p))
    (by clear * -; definability)
  have hWK : W ∈ K := h.subset_prod_mem hK hM hAD hDC hγ fun p hp => ((hW p).1 hp).1
  obtain ⟨hr, hwf⟩ := surj_isRank h.ord hg hgs (E := W) fun y x => by
    rw [hW, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hγK := hK.ord γ hγo
  -- `g` is the rank function of `W`
  have hgK : g ∈ K := hK.closed.mem_of_unique (P := fun g => IsRankFunction γ W g)
    (by kdefinability) hr fun g' h' => fun_ext_value h'.1 hr.1 (h'.2.1.trans hr.2.1.symm)
        fun x hx =>
      h'.eq hwf hr (subset_refl _) (fun _ _ _ => Iff.rfl) x (h'.2.1 ▸ hx)
  have hγ0 : (0 : M) ∈ γ := by
    obtain ⟨x, hx, -⟩ := hgs _ (h.omega_mem hK hM hAD)
    exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨x, hx⟩
  obtain ⟨π, hπK, hπ, hs⟩ := h.exists_surj hK hM hAD hDC hγ hγ0
  obtain ⟨σ, hσK, -, -, hv⟩ := hK.exists_graph hK.reals_mem (fun x => g ‘ (π ‘ x))
      (by kdefinability)
  refine mem_irrefl lam (h.lt_of_surj hK hM hAD h.ord hσK fun β hβ => ?_)
  obtain ⟨a, ha, rfl⟩ := hgs β hβ
  obtain ⟨x, hx, rfl⟩ := hs a ha
  exact ⟨x, hx, hv x hx⟩

/-- **`lam` is an infinite cardinal**, in the sense of the main statement. -/
theorem isInfCard : IsInfCard lam := by
  refine ⟨isOrd_iff.2 h.ord, ⟨ω, isOmega_iff.2 rfl, h.ord.transitive _ (h.omega_mem hK hM hAD)⟩,
    fun β hβ ⟨g, hg⟩ => ?_⟩
  exact h.not_surj hK hM hAD hDC (γ := β) (g := g) hβ (isSurj_iff.1 hg)

omit hK hAD hDC in
/-- `lam < Θ`. -/
theorem belowTheta : BelowTheta ((ω : M) ^ (ω : M)) lam := by
  obtain ⟨B, hB, rfl⟩ := h.attained
  exact (h.rk.isWadgeRank hB).belowTheta hM (isReals_iff.2 rfl)

omit hK in
/-- The sets of reals in `K` form an image of the set of reals. -/
theorem isRealImage {X : M} (hX : ∀ A ∈ X, A ⊆ (ω : M) ^ (ω : M) ∧ A ∈ K) : IsRealImage X := by
  obtain ⟨B, hB, hBl⟩ := h.attained
  obtain ⟨X₁, h₁⟩ := separation_exists X (fun A => WLE A B) wle_left_definable
  obtain ⟨X₂, h₂⟩ := separation_exists X (fun A => WLE A (((ω : M) ^ (ω : M)) \ B))
      wle_left_definable
  refine IsRealImage.mono ((isRealImage_wle B (X := X₁) fun A hA => ((h₁ A).1 hA).2).union
    (isRealImage_wle _ (X := X₂) fun A hA => ((h₂ A).1 hA).2)) fun A hA => ?_
  obtain ⟨hAR, hAK⟩ := hX A hA
  have := h.ord
  rcases h.rk.wle_or' hM hAD hDC hAR hB (hBl ▸ this.transitive _ ((h.mem_iff A hAR).1 hAK))
      with h' | h'
  · exact mem_union_iff.2 (.inl ((h₁ A).2 ⟨hA, h'⟩))
  · exact mem_union_iff.2 (.inr ((h₂ A).2 ⟨hA, h'⟩))

end IsCut

end ADPlus
