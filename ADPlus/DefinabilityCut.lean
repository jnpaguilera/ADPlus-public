import ADPlus.OrdinalDefinability
import ADPlus.CutCardinal
import ADPlus.NoWellorder

/-!
# The definability cut of a set, under `AD_ℝ`

For every set `A` there is a parameter `q`, consisting of `A` and codings of reals, such that
`RealOD q` is a cut class (`exists_isCutClass`). Under `AD` and Uniformization some set of reals is
not in `RealOD q`: for every real `x` some real is not definable from `q`, `x` and ordinals, since
the reals cannot be wellordered; a function choosing such a real for each `x` is not in the class.
So the manuscript's Lemma `cut` holds for `RealOD q`, without any background hypothesis
(`ADReal.exists_cut`).

If every set is definable from `q`, a real and ordinals, then `DC_ℝ` implies `DC`
(`DCReal.dc_of_RealOD`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M} {k : ℕ}

/-! ### Wellorders, and sets that are not definable -/
lemma WO.of_ordinals {X : M} (F : M → M) (hF : ℒₛₑₜ-function₁ F) (ho : ∀ x ∈ X, IsOrdinal (F x))
    (hi : ∀ x ∈ X, ∀ y ∈ X, F x = F y → x = y) : WO X := by
  refine .of_orderType (exists_orderType (fun x y => F x ∈ F y) (by clear * - hF; definability)
    (fun x hx y hy hne => ?_) fun S hS hne => exists_least_value F hF (fun x hx => ho x (hS x hx))
        hne)
  have := ho x hx
  have := ho y hy
  rcases IsOrdinal.mem_trichotomy (α := F x) (β := F y) with h | h | h
  exacts [.inl h, absurd (hi x hx y hy h) hne, .inr h]

/-- Every set all of whose elements are in `OD p` is wellorderable. -/
theorem OD.wo {p X : M} (h : ∀ x ∈ X, x ∈ OD p) : WO X := by
  let Q : M → M → Prop := fun x ξ => IsOrdinal ξ ∧ x = enum p ξ ∧ ∀ η ∈ ξ, x ≠ enum p η
  have hQ : ℒₛₑₜ-relation Q := by unfold Q; clear * -; definability
  have hu : ∀ x ∈ X, ∃! ξ, Q x ξ := fun x hx =>
    exists_least_ordinal (fun ξ => x = enum p ξ) (by clear * -; definability) (h x hx)
  have hF : ℒₛₑₜ-function₁ (fun x => the (Q x)) := by
    have : ℒₛₑₜ-relation (fun y x : M => (Q x y ∧ ∀ z, Q x z → z = y) ∨
      ((¬ ∃ y, Q x y ∧ ∀ z, Q x z → z = y) ∧ y = ∅)) := by clear * - hQ; definability
    exact this.of_iff fun v => the_iff _ _
  have hspec : ∀ x ∈ X, Q x (the (Q x)) := fun x hx => by
    obtain ⟨ξ, hξ, h⟩ := hu x hx; rw [the_eq hξ h]; exact hξ
  refine .of_ordinals _ hF (fun x hx => (hspec x hx).1) fun x hx y hy hxy => ?_
  rw [(hspec x hx).2.1, (hspec y hy).2.1, hxy]

/-- For each `p` some real is not in `OD p`. -/
theorem AD.exists_real_not_mem_OD (hM : M ⊨ ZF) (hAD : AD M) (p : M) :
    ∃ y ∈ (ω : M) ^ (ω : M), y ∉ OD p := by
  by_contra! h
  exact hAD.not_wo_reals hM (OD.wo h)

/-- Some set of pairs of reals is not definable from `q`, ordinals and a real. -/
theorem exists_not_mem_RealOD (hM : M ⊨ ZF) (hAD : AD M) (hU : Uniformization M) (q : M) :
    ∃ F ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), F ∉ RealOD q := by
  obtain ⟨E, hE⟩ := separation_exists (((ω : M) ^ (ω : M) : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => kpair.π₂ p ∉ OD ⟨q, kpair.π₁ p⟩ₖ) (by
      have : ℒₛₑₜ-relation (fun p x : M => x ∈ OD p) :=
          KDef.definable (OD.kdefinable (K := (∅ : Set M)))
      clear * - this
      have h : ℒₛₑₜ-predicate (fun p : M => ¬ (fun p x : M => x ∈ OD p)
          ⟨q, kpair.π₁ p⟩ₖ (kpair.π₂ p)) := by
        definability
      exact h)
  have hE' : ∀ x y, ⟨x, y⟩ₖ ∈ E ↔ (x ∈ (ω : M) ^ (ω : M) ∧ y ∈ (ω : M) ^ (ω : M)) ∧
      y ∉ OD (⟨q, x⟩ₖ : M) := fun x y => by rw [hE, kpair_mem_iff]; simp
  obtain ⟨D, F, hD, hF, hFE⟩ := hU _ E (isReals_iff.2 rfl)
  obtain rfl : D = (ω : M) ^ (ω : M) := by
    ext x
    refine (hD x).trans ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
    obtain ⟨y, hy, hyO⟩ := hAD.exists_real_not_mem_OD hM ⟨q, x⟩ₖ
    exact ⟨y, hy, app_iff.2 ((hE' _ _).2 ⟨⟨hx, hy⟩, hyO⟩)⟩
  have hF := isFunc_iff.1 hF
  refine ⟨F, hF, fun ⟨r, hr, hFr⟩ => ?_⟩
  refine ((hE' _ _).1 (app_iff.1 (hFE r (F ‘ r) (app_iff.2 (kpair_value_mem hF hr))))).2 ?_
  exact (OD.isDefClosed _).fun_mem (f := fun v => (v 0) ‘ (v 1)) (v := ![F, r]) (by kdefinability)
    (by simp [Fin.forall_fin_succ, hFr, (of_kpair_OD (self_mem_OD (⟨q, r⟩ₖ : M))).2])

/-! ### Selection functions and `DC` -/
/-- If every set is definable from `q`, ordinals and a real, every set has a selection function. -/
theorem exists_selection_of_RealOD {q : M} (hV : ∀ x, x ∈ RealOD q) (X : M) :
    ∃ g : M, IsSelection g X := by
  let Q : M → M → M → Prop := fun Y r y => r ∈ (ω : M) ^ (ω : M) ∧ y ∈ Y ∧ ∃ ξ, IsOrdinal ξ ∧
    y = enum ⟨q, r⟩ₖ ξ ∧ ∀ η ∈ ξ, ¬ ∃ s ∈ (ω : M) ^ (ω : M), enum ⟨q, s⟩ₖ η ∈ Y
  have hQ : ℒₛₑₜ-relation₃ Q := by unfold Q; clear * -; definability
  obtain ⟨g, hg⟩ := separation_exists ((℘ X ×ˢ ((ω : M) ^ (ω : M))) ×ˢ X)
    (fun p => ∃ Y r y, p = ⟨⟨Y, r⟩ₖ, y⟩ₖ ∧ Q Y r y) (by clear * - hQ; definability)
  have hg' : ∀ Y r y, Sel g Y r y ↔ (Y ⊆ X ∧ y ∈ X) ∧ Q Y r y := fun Y r y => by
    rw [Sel, hg, kpair_mem_iff, kpair_mem_iff, mem_power_iff]
    constructor
    · rintro ⟨⟨⟨hY, -⟩, hy⟩, Y', r', y', h, hq⟩
      obtain ⟨h₁, rfl⟩ := kpair_iff.1 h
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₁
      exact ⟨⟨hY, hy⟩, hq⟩
    · rintro ⟨⟨hY, hy⟩, hq⟩; exact ⟨⟨⟨hY, hq.1⟩, hy⟩, Y, r, y, rfl, hq⟩
  refine ⟨g, ⟨fun {Y r y y'} h h' => ?_, fun h => ((hg' _ _ _).1 h).2.1,
    fun h => ((hg' _ _ _).1 h).2.2.1, fun {Y} hY ⟨y, hy⟩ => ?_⟩⟩
  · obtain ⟨-, hr, hy, ξ, hξ, rfl, hm⟩ := (hg' _ _ _).1 h
    obtain ⟨-, -, hy', ξ', hξ', rfl, hm'⟩ := (hg' _ _ _).1 h'
    rcases IsOrdinal.mem_trichotomy (α := ξ) (β := ξ') with h | rfl | h
    exacts [absurd ⟨r, hr, hy⟩ (hm' ξ h), rfl, absurd ⟨r, hr, hy'⟩ (hm ξ' h)]
  · obtain ⟨s, hs, ζ, hζ, rfl⟩ := hV y
    obtain ⟨ξ, ⟨hξ, ⟨r, hr, h⟩, hmin⟩, -⟩ := exists_least_ordinal
      (fun ξ => ∃ s ∈ (ω : M) ^ (ω : M), enum ⟨q, s⟩ₖ ξ ∈ Y) (by clear * -; definability)
      ⟨ζ, hζ, s, hs, hy⟩
    exact ⟨r, _, (hg' _ _ _).2 ⟨⟨hY, hY _ h⟩, hr, h, ξ, hξ, rfl, hmin⟩⟩

theorem DCReal.dc_of_RealOD (h : DCReal M) {q : M} (hV : ∀ x, x ∈ RealOD q) : DC M :=
  h.dc (exists_selection_of_RealOD hV)

lemma RealOD.definable (q : M) : ℒₛₑₜ-predicate (fun x : M => x ∈ RealOD q) := by
  have : ℒₛₑₜ-relation (fun p x : M => x ∈ OD p) :=
      KDef.definable (OD.kdefinable (K := (∅ : Set M)))
  have h : ℒₛₑₜ-predicate (fun x : M => ∃ r ∈ (ω : M) ^ (ω : M),
      (fun p x : M => x ∈ OD p) ⟨q, r⟩ₖ x) := by definability
  exact h

lemma OD_subset_RealOD (q : M) : OD q ⊆ RealOD q := fun _ hx =>
  ⟨_, identity_mem_function ω, OD.subset_of_mem
    (of_kpair_OD (self_mem_OD (⟨q, identity ω⟩ₖ : M))).1 hx⟩

/-- **The class of sets definable from ordinals, a real and a parameter `q` is a cut class**, for a
parameter `q` that codes a given set `A`. -/
theorem exists_isCutClass (A : M) : ∃ q : M, A ∈ OD q ∧ IsCutClass (RealOD q) := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨e, he⟩ := exists_isEnum_modSet (M := M)
  let q : M := ⟨A, ⟨j, e⟩ₖ⟩ₖ
  obtain ⟨hA, h⟩ := of_kpair_OD (self_mem_OD q)
  obtain ⟨hj', he'⟩ := of_kpair_OD h
  have hs := OD_subset_RealOD q
  exact ⟨q, hA, RealOD.isDefClosed hj hj', RealOD.definable q,
    fun α hα => hs (ordinal_mem_OD q hα),
    fun x hx => ⟨x, hx, (of_kpair_OD (self_mem_OD (⟨q, x⟩ₖ : M))).2⟩, ⟨j, hs hj', hj⟩,
    ⟨e, hs he', he⟩⟩

/-- Under `AD` + Uniformization some set of reals is not in this class. -/
theorem exists_reals_not_mem_RealOD (hM : M ⊨ ZF) (hAD : AD M) (hU : Uniformization M) {q : M}
    (hP : IsCutClass (RealOD q)) : ∃ B ⊆ (ω : M) ^ (ω : M), B ∉ RealOD q := by
  obtain ⟨F, hF, hFq⟩ := exists_not_mem_RealOD hM hAD hU q
  obtain ⟨j, hj, hjc⟩ := hP.coding
  obtain ⟨B, hB⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun z => ⟨nth j z 0, nth j z 1⟩ₖ ∈ F)
    (by clear * -; definability)
  refine ⟨B, fun z hz => ((hB z).1 hz).1, fun hBK => hFq ?_⟩
  have hK := hP.closed
  refine hK.mem_of_unique (P := fun y => ∀ p, p ∈ y ↔ ∃ z ∈ B, p = ⟨nth j z 0, nth j z 1⟩ₖ)
    (by clear * - hj hBK; kdefinability) (fun p => ?_) fun y hy => ?_
  all_goals
    have key : ∀ p, p ∈ F ↔ ∃ z ∈ B, p = ⟨nth j z 0, nth j z 1⟩ₖ := fun p => by
      constructor
      · intro hp
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hF p hp)
        obtain ⟨z, hz, h0, h1, -⟩ := exists_code₃ hjc hx hy hy
        exact ⟨z, (hB z).2 ⟨hz, by rwa [h0, h1]⟩, by rw [h0, h1]⟩
      · rintro ⟨z, hz, rfl⟩; exact ((hB z).1 hz).2
  · exact key p
  · ext p; rw [hy, key]

/-- **Lemma `cut`** for the class of sets definable from ordinals, a real and `A`. -/
theorem ADReal.exists_cut {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hM : M ⊨ ZF) (h : ADReal M) (A : M) :
    ∃ q ρ lam : M, A ∈ OD q ∧ IsCutClass (RealOD q) ∧ IsCut (RealOD q) ρ lam := by
  obtain ⟨q, hA, hq⟩ := exists_isCutClass A
  obtain ⟨ρ, lam, hc⟩ := hq.exists_cut hM (h.ad hM) (h.dcReal hM)
    (exists_reals_not_mem_RealOD hM (h.ad hM) (h.uniformization hM) hq)
  exact ⟨q, ρ, lam, hA, hq, hc⟩

end ADPlus
