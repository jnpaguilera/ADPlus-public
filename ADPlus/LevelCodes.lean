import ADPlus.CodeProjection

/-!
# Coding relations on initial segments of the cut

* `IsCut.exists_param_prod`: for `γ < lam` there is a set in `K` whose sections at reals are all
subsets of `γ × γ`.
* `LevelData`: sequences of such sets `Un n` and of maps `Ph n` of the reals onto the ordinals
  `succ (g n)`, all of them in `OD q'` for one parameter `q' = ⟨q, r⟩`, together with the statement
that the coded relations are in `IB q'`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- Injective functions of an inner model are injective outside. -/
lemma Inner.injective_val [IsTransClass K] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {X δ b : Inner K}
    (hb : b ∈ δ ^ X) (hbi : ∀ x ∈ X, ∀ y ∈ X, b ‘ x = b ‘ y → x = y) :
    (∀ z ∈ X.val, b.val ‘ z ∈ δ.val) ∧ ∀ y ∈ X.val, ∀ z ∈ X.val, b.val ‘ y = b.val ‘ z → y = z := by
  have hv : ∀ z (hz : z ∈ X.val), (b ‘ (⟨z, X.mem_of_mem_val hz⟩ : Inner K)).val = b.val ‘ z :=
      fun z hz =>
    Inner.val_value' _ _
  refine ⟨fun z hz => ?_, fun y hy z hz h => ?_⟩
  · rw [← hv z hz]; exact Inner.mem_iff.1 (value_mem hb (Inner.mem_iff.2 hz))
  · have := hbi ⟨y, X.mem_of_mem_val hy⟩ (Inner.mem_iff.2 hy) ⟨z, X.mem_of_mem_val hz⟩
      (Inner.mem_iff.2 hz)
      (Inner.val_inj.1 (by rw [hv y hy, hv z hz, h]))
    exact congrArg (·.val) this

/-- A transitive class containing the reals contains, for every wellorderable image `X` of the
reals, a set whose sections at reals are all subsets of `X`. -/
theorem Inner.exists_param_wo [IsTransClass K] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hM : M ⊨ ZF) (hAD : AD M)
    (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {X : Inner K} (hX : WO X) (hXr : IsRealImage X) :
    ∃ U : Inner K, ∀ A ⊆ X.val, ∃ x ∈ (ω : M) ^ (ω : M), ∀ z ∈ X.val, ⟨x, z⟩ₖ ∈ U.val ↔ z ∈ A := by
  obtain ⟨δ, b, hδ, hb, hbi, hbs⟩ := hX.orderType
  obtain ⟨G, hG, hGd, hGr⟩ := hXr
  obtain ⟨g, hg⟩ := exists_graph' ((ω : Inner K) ^ (ω : Inner K)) (fun x => b ‘ (G ‘ x))
      (by clear * -; definability)
  have hgs : ∃ g : Inner K, ∀ β ∈ δ, ∃ x ∈ (ω : Inner K) ^ (ω : Inner K), g ‘ x = β :=
      ⟨g, fun β hβ => by
    obtain ⟨z, hz, rfl⟩ := hbs β hβ
    obtain ⟨x, hx⟩ := mem_range_iff.1 (hGr z hz)
    have hxR := hGd x (mem_domain_of_kpair_mem hx)
    exact ⟨x, hxR, by rw [hg x hxR, value_eq hG.mem_function hx]⟩⟩
  obtain ⟨U, hU⟩ := Inner.exists_param hM hAD hreal hδ hgs
  obtain ⟨U', hU'⟩ := separation_exists (((ω : Inner K) ^ (ω : Inner K)) ×ˢ X)
    (fun y => ⟨kpair.π₁ y, b ‘ (kpair.π₂ y)⟩ₖ ∈ U) (by clear * -; definability)
  refine ⟨U', fun A hA => ?_⟩
  -- the image of `A` under the enumeration
  obtain ⟨A', hA'⟩ := separation_exists δ.val (fun β => ∃ z ∈ A, b.val ‘ z = β)
      (by clear * -; definability)
  obtain ⟨x, hx, hxA⟩ := hU A' fun β hβ => ((hA' β).1 hβ).1
  refine ⟨x, hx, fun z hz => ?_⟩
  obtain ⟨hbm, hbj⟩ := Inner.injective_val hb hbi
  have h₁ : ⟨x, z⟩ₖ ∈ U'.val ↔ ⟨x, b.val ‘ z⟩ₖ ∈ U.val := by
    have hx' : (⟨x, hreal x hx⟩ : Inner K) ∈ (ω : Inner K) ^ (ω : Inner K) :=
      Inner.mem_iff.2 (Inner.val_reals hreal ▸ hx)
    have := hU' ⟨⟨x, hreal x hx⟩, ⟨z, X.mem_of_mem_val hz⟩⟩ₖ
    rw [Inner.kpair_mem_iff', kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, Inner.kpair_mem_iff',
        Inner.val_value'] at this
    exact this.trans ⟨fun h => h.2, fun h => ⟨⟨hx', Inner.mem_iff.2 hz⟩, h⟩⟩
  rw [h₁, hxA _ (hbm z hz), hA']
  constructor
  · rintro ⟨-, y, hy, hyb⟩
    exact hbj y (hA y hy) z hz hyb ▸ hy
  · exact fun h => ⟨hbm z hz, z, h, rfl⟩

/-- A universal set for the subsets of `γ × γ` in the class `K`. -/
theorem IsCut.exists_param_prod {ρ lam : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF)
    (hAD : AD M)
    (hDC : DCReal M) {γ : M} (hγ : γ ∈ lam) : ∃ U ∈ K, ∀ A ⊆ γ ×ˢ γ, ∃ x ∈ (ω : M) ^ (ω : M),
        ∀ z ∈ γ ×ˢ γ,
      ⟨x, z⟩ₖ ∈ U ↔ z ∈ A := by
  have hγo : IsOrdinal γ := .of_mem (h := h.ord) hγ
  obtain ⟨π, hπK, hπ, hs⟩ := h.exists_surj_succ hK hM hAD hDC hγ
  let R : M := (ω : M) ^ (ω : M)
  have hπH : HerK K π := hK.herK_function hπ hπK (fun _ hx => hK.herK_real hx)
    fun ξ hξ => hK.herK_ordinal (.of_mem (h := hγo.succ) hξ)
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
  obtain ⟨U, hU⟩ := Inner.exists_param_wo hM hAD hreal ((WO.ordinal hγ'o).prod (.ordinal hγ'o))
      (hri.prod hri)
  refine ⟨U.val, hK.inLReal_mem hπH U.property, ?_⟩
  rwa [Inner.val_prod] at hU

/-- `IB p X` grows with the parameter. -/
theorem IB.mono_param {p p' X : M} (hp : p ∈ OD p') (hX : X ∈ OD p) (hXR : X ⊆ (ω : M) ^ (ω : M)) :
    ∀ C ∈ IB p X, C ∈ IB p' X := by
  have hX' := OD.subset_of_mem hp hX
  exact IB.induction hX hXR (by clear * -; definability) (fun n hn m hm => IB.basic hX' hn hm)
    (fun C _ h => IB.compl hX' h) fun E hE h => IB.sUnion hX' (OD.subset_of_mem hp hE) fun C hC =>
        (h C hC).2

/-! ### One parameter for all levels -/

/-- The strict prewellordering given by `φ`. -/
noncomputable def ltSet (j φ : M) : M := {w ∈ (ω : M) ^ (ω : M) ; φ ‘ (nth j w 0) ∈ φ ‘ (nth j w 1)}

/-- The set of codes of true statements `⟨φ(a), φ(b)⟩ ∈ U_x`. -/
noncomputable def pairSet (j φ U : M) : M := {w ∈ (ω : M) ^ (ω : M) ;
  ⟨nth j w 0, ⟨φ ‘ (nth j (nth j w 1) 0), φ ‘ (nth j (nth j w 1) 1)⟩ₖ⟩ₖ ∈ U}

lemma mem_ltSet_iff {j φ w : M} : w ∈ ltSet j φ ↔ w ∈ (ω : M) ^ (ω : M) ∧ φ ‘ (nth j w 0)
    ∈ φ ‘ (nth j w 1) := by
  simp [ltSet]

lemma mem_pairSet_iff {j φ U w : M} : w ∈ pairSet j φ U ↔ w ∈ (ω : M) ^ (ω : M) ∧
    ⟨nth j w 0, ⟨φ ‘ (nth j (nth j w 1) 0), φ ‘ (nth j (nth j w 1) 1)⟩ₖ⟩ₖ ∈ U := by simp [pairSet]

instance ltSet.kdefinable {K : Set M} : KFun₂ K (ltSet : M → M → M) := by
  have h1 := one_kelem (K := K)
  have : KDef₃ K (fun a j φ : M => ∀ w, w ∈ a ↔ w ∈ (ω : M) ^ (ω : M) ∧ φ ‘ (nth j w 0)
      ∈ φ ‘ (nth j w 1)) := by
    kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_ltSet_iff]
  exact Iff.rfl

instance pairSet.kdefinable {K : Set M} : KFun₃ K (pairSet : M → M → M → M) := by
  have h1 := one_kelem (K := K)
  have h₁ : KFun₂ K (fun j w : M => nth j (nth j w 1) 0) := by kdefinability
  have h₂ : KFun₂ K (fun j w : M => nth j (nth j w 1) 1) := by kdefinability
  have : KDef₄ K (fun a j φ U : M => ∀ w, w ∈ a ↔ w ∈ (ω : M) ^ (ω : M) ∧
      ⟨nth j w 0, ⟨φ ‘ (nth j (nth j w 1) 0), φ ‘ (nth j (nth j w 1) 1)⟩ₖ⟩ₖ ∈ U) := by
    kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_pairSet_iff]
  exact Iff.rfl

/-- `z = ⟨φ, U⟩` codes the level `γ` with the parameter `p`. -/
def GoodLevel (j p γ z : M) : Prop := Onto (kpair.π₁ z) ((ω : M) ^ (ω : M)) (succ γ) ∧
  (∀ A ∈ ℘ (succ γ ×ˢ succ γ), ∃ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ succ γ ×ˢ succ γ,
      ⟨x, y⟩ₖ ∈ kpair.π₂ z ↔ y ∈ A) ∧
  ltSet j (kpair.π₁ z) ∈ IB p ((ω : M) ^ (ω : M)) ∧
  pairSet j (kpair.π₁ z) (kpair.π₂ z) ∈ IB p ((ω : M) ^ (ω : M))

instance GoodLevel.kdefinable {K : Set M} : KDef₄ K (GoodLevel : M → M → M → M → Prop) := by
  unfold GoodLevel
  refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> kdefinability

instance GoodLevel.definable : ℒₛₑₜ-relation₄[M] GoodLevel := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma GoodLevel.mono {j p p' γ z : M} (h : GoodLevel j p γ z) (hp : p ∈ OD p')
    : GoodLevel j p' γ z :=
  ⟨h.1, h.2.1, IB.mono_param hp (reals_mem_OD p) (subset_refl _) _ h.2.2.1,
    IB.mono_param hp (reals_mem_OD p) (subset_refl _) _ h.2.2.2⟩

/-- The member of `OD p` of least index that codes the level `γ`. -/
noncomputable def leastLevel (j p γ : M) : M :=
  the fun z => z ∈ OD p ∧ GoodLevel j p γ z ∧ ∀ ξ ∈ odIdx p z, ¬ GoodLevel j p γ (enum p ξ)

instance leastLevel.kdefinable {K : Set M} : KFun₃ K (leastLevel : M → M → M → M) :=
  KFun.the (P := fun v z => z ∈ OD (v 1) ∧ GoodLevel (v 0) (v 1) (v 2) z ∧
    ∀ ξ ∈ odIdx (v 1) z, ¬ GoodLevel (v 0) (v 1) (v 2) (enum (v 1) ξ)) (by kdefinability)

instance leastLevel.definable : ℒₛₑₜ-function₃[M] leastLevel := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma leastLevel_spec {j p γ z : M} (hz : z ∈ OD p) (h : GoodLevel j p γ z) :
    leastLevel j p γ ∈ OD p ∧ GoodLevel j p γ (leastLevel j p γ) := by
  obtain ⟨ξ, hξ, rfl⟩ := hz
  obtain ⟨η, ⟨h₁, h₂, h₃⟩, -⟩ := exists_least_ordinal (fun ξ => GoodLevel j p γ (enum p ξ))
      (by clear * -; definability)
    ⟨ξ, hξ, h⟩
  have hη : enum p η ∈ OD p := ⟨η, h₁, rfl⟩
  have hidx : odIdx p (enum p η) = η := by
    obtain ⟨ho, he, hm⟩ := odIdx_spec hη
    rcases IsOrdinal.mem_trichotomy (α := odIdx p (enum p η)) (β := η) with h' | h' | h'
    · exact absurd (he ▸ h₂) (h₃ _ h')
    · exact h'
    · exact absurd rfl (hm η h')
  have : leastLevel j p γ = enum p η := by
    refine the_eq ⟨hη, h₂, by rwa [hidx]⟩ fun z ⟨hz, hzg, hzm⟩ => ?_
    obtain ⟨ho, he, -⟩ := odIdx_spec hz
    refine odIdx_inj hz hη ?_
    rw [hidx]
    rcases IsOrdinal.mem_trichotomy (α := odIdx p z) (β := η) with h' | h' | h'
    · exact absurd (he ▸ hzg) (h₃ _ h')
    · exact h'
    · exact absurd h₂ (hzm η h')
  rw [this]; exact ⟨hη, h₂⟩

section
variable {j c F q ρ lam : M} (h : IsCut (RealOD q) ρ lam) (hK : IsCutClass (RealOD q))
    (hM : M ⊨ ZF) (hR : ADReal M)
  (hj : IsCoding j) (hjq : j ∈ OD q)
include h hK hM hR hj hjq

omit hj in
/-- Every level is coded in `OD ⟨q, s⟩` for some real `s`. -/
lemma IsCut.exists_goodLevel {γ : M} (hγ : γ ∈ lam) : ∃ s ∈ (ω : M) ^ (ω : M), ∃ z ∈ OD ⟨q, s⟩ₖ,
    GoodLevel j ⟨q, s⟩ₖ γ z := by
  have hAD := hR.ad hM
  have hDC := hR.dcReal hM
  have hjK : j ∈ RealOD q := OD_subset_RealOD q hjq
  obtain ⟨φ, hφK, hφ⟩ := h.exists_surj_succ hK hM hAD hDC hγ
  obtain ⟨U, hUK, hU⟩ := h.exists_param_prod hK hM hAD hDC (h.succ_mem hK hM hAD hDC hγ)
  have h₁ : ltSet j φ ∈ RealOD q := by
    have := hK.closed.fun_mem (f := fun v : Fin 2 → M => ltSet (v 0) (v 1)) (by kdefinability)
        (v := ![j, φ])
      (by simp [Fin.forall_fin_succ, hjK, hφK])
    simpa using this
  have h₂ : pairSet j φ U ∈ RealOD q := by
    have := hK.closed.fun_mem (f := fun v : Fin 3 → M => pairSet (v 0) (v 1) (v 2))
        (by kdefinability) (v := ![j, φ, U])
      (by simp [Fin.forall_fin_succ, hjK, hφK, hUK])
    simpa using this
  obtain ⟨s₁, hs₁, hI₁⟩ := hR.exists_real_mem_IB hM hK (fun w hw => (mem_ltSet_iff.1 hw).1) h₁
  obtain ⟨s₂, hs₂, hI₂⟩ := hR.exists_real_mem_IB hM hK (fun w hw => (mem_pairSet_iff.1 hw).1) h₂
  -- one real for all parameters
  obtain ⟨s, hs, hsp⟩ := hK.closed.kpair_mem (hK.closed.kpair_mem hφK hUK)
    (hK.closed.kpair_mem (hK.real s₁ hs₁) (hK.real s₂ hs₂))
  obtain ⟨hφU, hss⟩ := of_kpair_OD hsp
  obtain ⟨hs₁p, hs₂p⟩ := of_kpair_OD hss
  have hqp := (of_kpair_OD (self_mem_OD (⟨q, s⟩ₖ : M))).1
  have hKp := OD.isDefClosed (⟨q, s⟩ₖ : M)
  refine ⟨s, hs, _, hφU, ?_⟩
  refine ⟨by simpa using hφ, fun A hA => by simpa using hU A (mem_power_iff.1 hA), ?_, ?_⟩
  · simpa using IB.mono_param (hKp.kpair_mem hqp hs₁p) (reals_mem_OD _) (subset_refl _) _ hI₁
  · simpa using IB.mono_param (hKp.kpair_mem hqp hs₂p) (reals_mem_OD _) (subset_refl _) _ hI₂

/-- **One parameter for all levels.** -/
theorem IsCut.exists_levels {g : M} (hg : g ∈ lam ^ (ω : M)) : ∃ r ∈ (ω : M) ^ (ω : M), ∃ Z : M,
    ∀ n ∈ (ω : M),
    Z ‘ n ∈ OD ⟨q, r⟩ₖ ∧ GoodLevel j ⟨q, r⟩ₖ (g ‘ n) (Z ‘ n) := by
  obtain ⟨f, hf, hfs⟩ := (hR.dcReal hM).exists_seq (fun n s => s ∈ (ω : M) ^ (ω : M) ∧
      ∃ z ∈ OD ⟨q, s⟩ₖ,
    GoodLevel j ⟨q, s⟩ₖ (g ‘ n) z) (by clear * -; definability) (fun n hn => by
      obtain ⟨s, hs, h'⟩ := h.exists_goodLevel hK hM hR hjq (value_mem hg hn)
      exact ⟨s, hs, h'⟩) fun _ _ h => h.1
  obtain ⟨r, hr, hrf⟩ := exists_code hj hf
  obtain ⟨Z, hZ⟩ := exists_graph' (ω : M) (fun n => leastLevel j ⟨q, f ‘ n⟩ₖ (g ‘ n))
      (by clear * -; definability)
  refine ⟨r, hr, Z, fun n hn => ?_⟩
  obtain ⟨-, z, hz, hzg⟩ := hfs n hn
  obtain ⟨h₁, h₂⟩ := leastLevel_spec hz hzg
  obtain ⟨hqp, hrp⟩ := of_kpair_OD (self_mem_OD (⟨q, r⟩ₖ : M))
  have hKp := OD.isDefClosed (⟨q, r⟩ₖ : M)
  have hfp : f ‘ n ∈ OD (⟨q, r⟩ₖ : M) := by
    rw [← hrf n hn]
    have := hKp.fun_mem (f := fun v : Fin 3 → M => nth (v 0) (v 1) (v 2)) (by kdefinability)
        (v := ![j, r, n])
      (by simp [Fin.forall_fin_succ, OD.subset_of_mem hqp hjq, hrp,
          ordinal_mem_OD _ (IsOrdinal.nat hn)])
    simpa using this
  have hpp := hKp.kpair_mem hqp hfp
  rw [hZ n hn]
  exact ⟨OD.subset_of_mem hpp h₁, h₂.mono hpp⟩

end

/-! ### Coordinate tests -/

/-- The reals of `φ`-rank less than `α`. -/
noncomputable def belowSet (φ α : M) : M := {x ∈ (ω : M) ^ (ω : M) ; φ ‘ x ∈ α}

lemma mem_belowSet_iff {φ α x : M} : x ∈ belowSet φ α ↔ x ∈ (ω : M) ^ (ω : M) ∧ φ ‘ x ∈ α :=
    by simp [belowSet]

instance belowSet.kdefinable {K : Set M} : KFun₂ K (belowSet : M → M → M) := by
  have : KDef₃ K (fun a φ α : M => ∀ x, x ∈ a ↔ x ∈ (ω : M) ^ (ω : M) ∧ φ ‘ x ∈ α) :=
      by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_belowSet_iff]
  exact Iff.rfl

instance belowSet.definable : ℒₛₑₜ-function₂[M] belowSet := KDef.definable (K := (∅ : Set M))
    inferInstance

section
variable {j c F p : M} (hM : M ⊨ ZF) (hR : ADReal M) (h : IsDegSys j c F) (hj : j ∈ OD p)
    (hF : F ∈ OD p)
include hM hR h hj hF

/-- The successor step. -/
lemma belowSet_succ {φ γ β : M} (hγ : IsOrdinal γ) (hφ : Onto φ ((ω : M) ^ (ω : M)) (succ γ))
    (hlt : ltSet j φ ∈ IB p ((ω : M) ^ (ω : M))) (hβ : IsOrdinal β)
        (ih : belowSet φ β ∈ IB p ((ω : M) ^ (ω : M))) :
    belowSet φ (succ β) ∈ IB p ((ω : M) ^ (ω : M)) := by
  have hR' := reals_mem_OD p
  have h1ω : (1 : M) ∈ (ω : M) := one_mem_ω
  have hjK : KElem (OD p) j := .of_mem hj
  have h1K := one_kelem (K := OD p)
  have hc₀ := ContFn.nth h.coding (zero_mem_ω (V := M))
  have hc₁ := ContFn.nth h.coding h1ω
  -- the relation `φ(y) < φ(x)`, `¬ φ(y) < β`
  obtain ⟨W₁, hW₁⟩ := separation_exists ((ω : M) ^ (ω : M))
      (fun w => rpair j (nth j w 1) (nth j w 0) ∈ ltSet j φ)
    (by clear * -; definability)
  obtain ⟨W₂, hW₂⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun w => nth j w 1 ∈ belowSet φ β)
      (by clear * -; definability)
  have hW₁I := IB.preimage (hc₁.rpair h.coding hc₀) (by clear * - hjK h1K; kdefinability)
      _ hlt W₁ hW₁
  have hW₂I := IB.preimage hc₁ (by clear * - hjK h1K; kdefinability) _ ih W₂ hW₂
  obtain ⟨E, hE⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => InProj j (W₁ \ W₂) x)
      (by clear * -; definability)
  have hEI := hR.proj_mem_IB hM h hj hF (IB.sdiff hR' hW₁I hW₂I) (E := E) fun x => by
    rw [hE]
    refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
    obtain ⟨w, hw, rfl⟩ := hx
    exact hc₀.mem w ((hW₁ w).1 (mem_sdiff_iff.1 hw).1).1
  have : belowSet φ (succ β) = ((ω : M) ^ (ω : M)) \ E := by
    ext x
    rw [mem_belowSet_iff, mem_sdiff_iff, hE]
    refine and_congr_right fun hx => ?_
    have hφx : IsOrdinal (φ ‘ x) := .of_mem (h := hγ.succ) (value_mem hφ.1 hx)
    constructor
    · rintro hxβ ⟨-, w, hw, hwx⟩
      obtain ⟨h₁, h₂⟩ := mem_sdiff_iff.1 hw
      obtain ⟨hwR, h₁⟩ := (hW₁ w).1 h₁
      have := (mem_ltSet_iff.1 h₁).2
      rw [nth_rpair₀ h.coding (hc₁.mem w hwR) (hc₀.mem w hwR), nth_rpair₁ h.coding (hc₁.mem w hwR)
          (hc₀.mem w hwR), hwx]
        at this
      refine h₂ ((hW₂ w).2 ⟨hwR, mem_belowSet_iff.2 ⟨hc₁.mem w hwR, ?_⟩⟩)
      rcases mem_succ_iff.1 hxβ with h' | h'
      · rwa [h'] at this
      · exact hβ.transitive _ h' _ this
    · intro hxE
      by_contra hcon
      have hβx : β ∈ φ ‘ x := by
        rcases IsOrdinal.mem_trichotomy (α := β) (β := φ ‘ x) with h' | h' | h'
        · exact h'
        · exact absurd (mem_succ_iff.2 (.inl h'.symm)) hcon
        · exact absurd (mem_succ_iff.2 (.inr h')) hcon
      obtain ⟨y, hy, hyβ⟩ := hφ.2 β (hγ.succ.transitive _ (value_mem hφ.1 hx) _ hβx)
      have hw := rpair_mem h.coding hx hy
      refine hxE ⟨hx, rpair j x y, mem_sdiff_iff.2 ⟨(hW₁ _).2 ⟨hw, mem_ltSet_iff.2 ⟨?_, ?_⟩⟩,
          fun h' => ?_⟩,
        nth_rpair₀ h.coding hx hy⟩
      · rw [nth_rpair₀ h.coding hx hy, nth_rpair₁ h.coding hx hy]; exact rpair_mem h.coding hy hx
      · rw [nth_rpair₀ h.coding hx hy, nth_rpair₁ h.coding hx hy, nth_rpair₀ h.coding hy hx,
          nth_rpair₁ h.coding hy hx, hyβ]
        exact hβx
      · have := (mem_belowSet_iff.1 ((hW₂ _).1 h').2).2
        rw [nth_rpair₁ h.coding hx hy, hyβ] at this
        exact mem_irrefl _ this
  rw [this]; exact IB.compl hR' hEI

/-- All initial segments of the prewellordering are generated. -/
theorem belowSet_mem_IB {φ γ : M} (hγ : IsOrdinal γ) (hφp : φ ∈ OD p)
    (hφ : Onto φ ((ω : M) ^ (ω : M)) (succ γ))
    (hlt : ltSet j φ ∈ IB p ((ω : M) ^ (ω : M))) {α : M} (hα : IsOrdinal α) :
    belowSet φ α ∈ IB p ((ω : M) ^ (ω : M)) := by
  by_contra hcon
  obtain ⟨α, ⟨hα, hcon, hmin⟩, -⟩ := exists_least_ordinal (fun α =>
      belowSet φ α ∉ IB p ((ω : M) ^ (ω : M)))
    (by clear * -; definability) ⟨α, hα, hcon⟩
  have hK := OD.isDefClosed p
  obtain ⟨E, hEp, hE⟩ : ∃ E ∈ OD p, ∀ C, C ∈ E ↔ C ∈ ℘ ((ω : M) ^ (ω : M)) ∧ ∃ β ∈ α,
      C = belowSet φ (succ β) := by
    refine hK.sep_mem ?_ (powerReals_mem hK)
    have h₁ : KElem (OD p) φ := .of_mem hφp
    have h₂ : KElem (OD p) α := .of_mem (ordinal_mem_OD _ hα)
    clear * - h₁ h₂; kdefinability
  have : belowSet φ α = ⋃ˢ E := by
    ext x
    rw [mem_belowSet_iff, mem_sUnion_iff]
    constructor
    · rintro ⟨hx, hxα⟩
      exact ⟨_, (hE _).2 ⟨mem_power_iff.2 fun y hy => (mem_belowSet_iff.1 hy).1, _, hxα, rfl⟩,
        mem_belowSet_iff.2 ⟨hx, by simp⟩⟩
    · rintro ⟨C, hC, hx⟩
      obtain ⟨-, β, hβ, rfl⟩ := (hE C).1 hC
      obtain ⟨hx, h'⟩ := mem_belowSet_iff.1 hx
      rcases mem_succ_iff.1 h' with h' | h'
      · exact ⟨hx, h' ▸ hβ⟩
      · exact ⟨hx, hα.transitive _ hβ _ h'⟩
  refine hcon (this ▸ IB.sUnion (reals_mem_OD p) hEp fun C hC => ?_)
  obtain ⟨-, β, hβ, rfl⟩ := (hE C).1 hC
  exact belowSet_succ hM hR h hj hF hγ hφ hlt (.of_mem hβ) (not_not.1 (hmin β hβ))

end

end ADPlus
