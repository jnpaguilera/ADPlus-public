import ADPlus.Absoluteness
import ADPlus.DependentChoice
import ADPlus.Uniformization

/-!
# `DC` in `L(D, ℝ)`

This is the main part of the manuscript's Lemma `loc`(1). Let `M` be a model of ZF and `D` a set of
reals of `M`. If `M` satisfies `DC_ℝ`, then `L(D, ℝ)` satisfies full `DC` (`LReal.dc`).

`DC` is not assumed of `M`. The only use of choice is `DC_ℝ` in `M`, in the proof that `L(D, ℝ)`
satisfies `DC_ℝ` (`DCReal.inner`): the sequence of reals obtained in `M` belongs to `L(D, ℝ)`
because it is coded by a real. The rest of the argument takes place inside `L(D, ℝ)`, where every
set has a selection function.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Being a function from `X` to `Y` is absolute. -/
lemma mem_function_iff' {f X Y : Inner K} : f ∈ Y ^ X ↔ f.val ∈ Y.val ^ X.val := by
  rw [mem_function_iff, mem_function_iff, subset_iff, val_prod]
  refine and_congr_right fun hf => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x' : Inner K, x'.val = x := ⟨⟨x, X.mem_of_mem_val hx⟩, rfl⟩
    have hx' : ∃! y, ⟨x, y⟩ₖ ∈ f := h x (mem_iff.2 hx)
    obtain ⟨y, hy, hu⟩ := hx'
    refine ⟨y.val, (kpair_mem_iff' (x := x) (y := y)).1 hy,
      fun y' (hy' : ⟨x.val, y'⟩ₖ ∈ f.val) => ?_⟩
    obtain ⟨y', rfl⟩ : ∃ y'' : Inner K, y''.val = y' :=
      ⟨⟨y', (of_kpair (f.mem_of_mem_val hy')).2⟩, rfl⟩
    exact congrArg val (hu y' (kpair_mem_iff'.2 hy'))
  · have hx' : ∃! y, ⟨x.val, y⟩ₖ ∈ f.val := h x.val (mem_iff.1 hx)
    obtain ⟨y, hy, hu⟩ := hx'
    obtain ⟨y, rfl⟩ : ∃ y' : Inner K, y'.val = y :=
      ⟨⟨y, (of_kpair (f.mem_of_mem_val hy)).2⟩, rfl⟩
    exact ⟨y, (kpair_mem_iff' (x := x) (y := y)).2 hy, fun y' (hy' : ⟨x, y'⟩ₖ ∈ f) =>
      val_inj.1 (hu y'.val (kpair_mem_iff'.1 hy'))⟩

lemma val_value {f X Y x : Inner K} (hf : f ∈ Y ^ X) (hx : x ∈ X) :
    (f ‘ x).val = f.val ‘ x.val :=
  (value_eq (mem_function_iff'.1 hf) (kpair_mem_iff'.1 (kpair_value_mem hf hx))).symm

lemma app_iff' {f x y : Inner K} : App f x y ↔ App f.val x.val y.val := by
  rw [app_iff, app_iff, kpair_mem_iff']

@[simp] lemma val_zero : (0 : Inner K).val = 0 := val_empty

@[simp] lemma val_one : (1 : Inner K).val = 1 := by rw [one_def, one_def, val_singleton, val_zero]

@[simp] lemma val_compose (R S : Inner K) : (compose R S).val = compose R.val S.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_compose_iff, kpair_mem_iff']
    constructor
    · rintro ⟨a, b, c, hab, hbc, rfl⟩
      exact ⟨a.val, b.val, c.val, hab, hbc, by simp⟩
    · rintro ⟨a, b, c, hab, hbc, hz⟩
      have h₁ := of_kpair (R.mem_of_mem_val hab)
      exact ⟨⟨a, h₁.1⟩, ⟨b, h₁.2⟩, ⟨c, (of_kpair (S.mem_of_mem_val hbc)).2⟩, hab, hbc,
        val_inj.1 (by simpa using hz)⟩
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := mem_compose_iff.1 hz
    simpa using (⟨⟨a, (of_kpair (R.mem_of_mem_val hab)).1⟩,
      ⟨c, (of_kpair (S.mem_of_mem_val hbc)).2⟩⟩ₖ : Inner K).property

/-- If `K` contains all reals of `M`, it has the same set of reals. -/
lemma val_reals (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) :
    ((ω : Inner K) ^ (ω : Inner K)).val = (ω : M) ^ (ω : M) :=
  val_eq_of (fun z => by rw [mem_function_iff', val_ω]) hreal

lemma isCoding_val {j : Inner K} (hj : IsCoding j) : IsCoding j.val := by
  have hω : ∀ n ∈ (ω : M), ∃ n' ∈ (ω : Inner K), n'.val = n := fun n hn => by
    have hn' : n ∈ (ω : Inner K).val := by simpa using hn
    exact ⟨⟨n, mem_of_mem_val _ hn'⟩, mem_iff.2 hn', rfl⟩
  refine ⟨?_, fun n hn m hm k hk l hl h => ?_⟩
  · refine mem_function_of_mem_function_of_subset (Y₁ := ((ω : Inner K) ^ (ω : Inner K)).val) ?_
      fun x hx => ?_
    · simpa using mem_function_iff'.1 hj.1
    · simpa using mem_function_iff'.1 (mem_iff.2 hx :
        (⟨x, mem_of_mem_val _ hx⟩ : Inner K) ∈ (ω : Inner K) ^ (ω : Inner K))
  · obtain ⟨n, hn', rfl⟩ := hω n hn
    obtain ⟨m, hm', rfl⟩ := hω m hm
    obtain ⟨k, hk', rfl⟩ := hω k hk
    obtain ⟨l, hl', rfl⟩ := hω l hl
    rw [← val_value hj.1 hn', ← val_value hj.1 hm', ← val_value (value_mem hj.1 hn') hk',
      ← val_value (value_mem hj.1 hm') hl', val_inj] at h
    obtain ⟨rfl, rfl⟩ := hj.2 n hn' m hm' k hk' l hl' h
    exact ⟨rfl, rfl⟩

end Inner

/-- **`DC_ℝ` passes to transitive classes with the same reals.** -/
theorem DCReal.inner {K : Set M} [IsTransClass K] (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hreal : ∀ x R : M, IsReals R → x ε R → x ∈ K) (h : DCReal M) : DCReal (Inner K) := by
  intro R X E hR hXR hne hserial
  have : Nonempty (Inner K) := ⟨R⟩
  have : Nonempty M := ⟨R.val⟩
  have := ToFoundation.models_ZF hM
  have := ToFoundation.models_ZF hKZF
  have hreal' : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K := fun x hx => hreal x _ (isReals_iff.2 rfl) hx
  obtain rfl := isReals_iff.1 hR
  have hRv := Inner.val_reals hreal'
  -- a chain `f` in `M`
  obtain ⟨x₀, hx₀⟩ := hne
  have hXR' : X.val ⊆ (ω : M) ^ (ω : M) := hRv ▸ Inner.subset_iff.1 hXR
  obtain ⟨_, f, hω, hf, hchain⟩ := h _ X.val E.val (isReals_iff.2 rfl) hXR'
    ⟨x₀.val, Inner.mem_iff.1 hx₀⟩ fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hserial ⟨x, X.mem_of_mem_val hx⟩ (Inner.mem_iff.2 hx)
      exact ⟨y.val, Inner.mem_iff.1 hy, Inner.app_iff'.1 hxy⟩
  obtain rfl := isOmega_iff.1 hω
  have hf' := isFunc_iff.1 hf
  -- `f` is coded by a real `z`, which belongs to `K`
  obtain ⟨j, hj⟩ := exists_coding_seq (M := Inner K)
  obtain ⟨z, hz, hzf⟩ := exists_code (Inner.isCoding_val hj)
    (mem_function_of_mem_function_of_subset hf' hXR')
  let z' : Inner K := ⟨z, hreal' z hz⟩
  have hdec : ∀ n ∈ (ω : Inner K), (nth j z' n).val = f ‘ n.val := fun n hn => by
    have hn' : n.val ∈ (ω : M) := by simpa using Inner.mem_iff.1 hn
    rw [← hzf n.val hn', nth, nth, Inner.val_compose, Inner.val_value hj.1 hn]
  -- `K` recovers the chain from `z`
  obtain ⟨c, hc, hcr⟩ := exists_graph (X := (ω : Inner K)) (Y := X) (fun n => nth j z' n)
    (by clear * -; definability) fun n hn => Inner.mem_iff.2 (by
      rw [hdec n hn]
      exact value_mem hf' (by simpa using Inner.mem_iff.1 hn))
  refine ⟨ω, c, isOmega_iff.2 rfl, isFunc_iff.2 hc, fun n s x y hn hs hx hy => ?_⟩
  obtain rfl := isSucc_iff.1 hs
  have hn' : n.val ∈ (ω : M) := by simpa using Inner.mem_iff.1 hn
  obtain rfl := ((hcr _ _).1 (app_iff.1 hx)).2
  obtain rfl := ((hcr _ _).1 (app_iff.1 hy)).2
  rw [Inner.app_iff', hdec n hn, hdec _ (ω_succ_closed hn), Inner.val_succ]
  exact hchain n.val _ _ _ hn' (isSucc_iff.2 rfl) (app_iff.2 (kpair_value_mem hf' hn'))
    (app_iff.2 (kpair_value_mem hf' (ω_succ_closed hn')))

/-- **`L(D, ℝ)` satisfies full `DC`**, in every model of ZF + `DC_ℝ`. -/
theorem LReal.dc (hM : M ⊨ ZF) (h : DCReal M) {D R : M} (hR : IsReals R) (hD : Sub D R) :
    DC (LReal D R) := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have hN := LReal.models_ZF hM D R
  let D' : LReal D R := ⟨D, inLReal_left D R⟩
  have : Nonempty (LReal D R) := ⟨D'⟩
  have := ToFoundation.models_ZF hN
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  obtain rfl := isReals_iff.1 hR
  have hreal : ∀ x ∈ (ω : M) ^ (ω : M), InLReal D ((ω : M) ^ (ω : M)) x := fun x hx =>
    (inLReal_right D _).of_mem hx
  have hRv : ((ω : LReal D ((ω : M) ^ (ω : M))) ^ (ω : LReal D ((ω : M) ^ (ω : M)))) =
      ⟨(ω : M) ^ (ω : M), inLReal_right D _⟩ := Inner.ext (Inner.val_reals hreal)
  refine DCReal.dc (h.inner hM hN fun x R' hR' hx => ?_) fun X => ?_
  · obtain rfl := isReals_iff.1 hR'
    exact hreal x hx
  · refine exists_selection_of_inLReal (D := D') (Inner.subset_iff.2 ?_) (fun x => ?_) X
    · rw [hRv]; exact hD
    · rw [hRv]; exact LReal.inLReal hM _ _ x

/-- **From `AD_ℝ`**: if `M` satisfies ZF + `AD_ℝ`, then `L(D, ℝ)` satisfies `DC` for every set `D`
of reals. -/
theorem ADReal.lReal_dc (hM : M ⊨ ZF) (h : ADReal M) {D R : M} (hR : IsReals R) (hD : Sub D R) :
    DC (LReal D R) := LReal.dc hM (h.dcReal hM) hR hD

end ADPlus
