import ADPlus.Plays

/-!
# `AD_ℝ` implies Uniformization and `DC_ℝ`

Section 1 of the manuscript; Remark 6.25 of Larson's book. Everything takes place in an arbitrary
model `M` of ZF, which may be ill-founded and have a nonstandard `ω`. The payoff set, the
uniformizing function and the infinite chain are obtained as elements of `M` from Separation and
recursion along the `ω` of `M`. Strategies are elements of `M` provided by `AD_ℝ`. No choice
principle is used in `M`.
-/

universe u

namespace ADPlus

/-- **Uniformization**: for every relation `E` there is a function `F` with real values, defined on
exactly the reals `x` for which there is a real `y` with `⟨x, y⟩ ∈ E`, such that `⟨x, F(x)⟩ ∈ E` for
all these `x`. Here `D` is the domain of `F`. Only the pairs of reals in `E` matter. -/
def Uniformization (M : Type u) [setLang.Structure M] : Prop :=
  ∀ R E : M, IsReals R → ∃ D F, (∀ x, x ε D ↔ x ε R ∧ ∃ y, y ε R ∧ App E x y) ∧
    IsFunc F D R ∧ ∀ x y, App F x y → App E x y

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

/-! ### The one-round game -/

section game

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The payoff set for player I in the game for the relation `E` on `R`. Player I plays `x` at
stage `0` and player II answers with `y` at stage `1`; the other moves are irrelevant. Player I wins
if `x` has some `E`-successor in `R` but `y` is not one. -/
noncomputable def uniformizationPayoff (R E : M) : M :=
  {p ∈ R ^ (ω : M) ; ∃ x, ⟨0, x⟩ₖ ∈ p ∧ (∃ y ∈ R, ⟨x, y⟩ₖ ∈ E) ∧
    ∀ y, ⟨1, y⟩ₖ ∈ p → ⟨x, y⟩ₖ ∉ E}

lemma mem_uniformizationPayoff_iff {R E p : M} : p ε uniformizationPayoff R E ↔
    p ∈ R ^ (ω : M) ∧ ∃ x, ⟨0, x⟩ₖ ∈ p ∧ (∃ y ∈ R, ⟨x, y⟩ₖ ∈ E) ∧
      ∀ y, ⟨1, y⟩ₖ ∈ p → ⟨x, y⟩ₖ ∉ E := by
  rw [mem_iff_mem, uniformizationPayoff, mem_sep_iff]

lemma isEvenNat_zero' (hM : M ⊨ ZF) : IsEvenNat (0 : M) :=
  isEvenNat_zero hM (isEmp_iff.2 zero_def)

lemma one_eq_succ_zero : (1 : M) = succ 0 := by
  ext z; simp [one_def, mem_succ_iff, zero_def]

lemma not_isEvenNat_one (hM : M ⊨ ZF) : ¬ IsEvenNat (1 : M) := fun h =>
  (isEvenNat_succ hM (isOmega_iff.2 rfl) (mem_iff_mem.2 zero_mem_ω)
    (isSucc_iff.2 one_eq_succ_zero)).1 h (isEvenNat_zero' hM)

/-- Player I has no winning strategy: player II answers I's first move `x` by an `E`-successor of
`x`, if there is one. -/
lemma not_winning_I (hM : M ⊨ ZF) {R E σ : M} (hσ : IsStrategy σ R) :
    ¬ ∀ p, IsPlay p R → FollowsI σ p → p ε uniformizationPayoff R E := by
  intro hwin
  have hσ' : σ ∈ R ^ finSeq R := isStrategy_iff.1 hσ
  have hnil : (∅ : M) ∈ finSeq R := mem_finSeq_iff.2
    ⟨0, zero_mem_ω, by simpa [zero_def] using mem_function.intro (by simp) (by simp)⟩
  -- `x` is the first move of `σ`
  let x := σ ‘ ∅
  have hx : ⟨∅, x⟩ₖ ∈ σ := kpair_value_mem hσ' hnil
  have hxR : x ∈ R := value_mem hσ' hnil
  obtain ⟨y, hyR, hy⟩ : ∃ y ∈ R, (∃ z ∈ R, ⟨x, z⟩ₖ ∈ E) → ⟨x, y⟩ₖ ∈ E := by
    by_cases h : ∃ z ∈ R, ⟨x, z⟩ₖ ∈ E
    · obtain ⟨z, hz, hxz⟩ := h
      exact ⟨z, hz, fun _ => hxz⟩
    · exact ⟨x, hxR, fun h' => (h h').elim⟩
  obtain ⟨p, hp, hpy, hfol⟩ := exists_play hσ' one_mem_ω hyR
  have hpA := hwin p (isPlay_iff.2 hp) fun w n hw hn hev => by
    obtain rfl := isOmega_iff.1 hw
    exact followsAt_iff.2 ⟨p ‘ n, hfol n hn fun h => not_isEvenNat_one hM (h ▸ hev),
      kpair_value_mem hp hn⟩
  obtain ⟨-, x', hx', hsucc, hnot⟩ := mem_uniformizationPayoff_iff.1 hpA
  have : IsFunction σ := IsFunction.of_mem hσ'
  have h0 := hfol 0 zero_mem_ω zero_ne_one
  rw [show p ↾ (0 : M) = ∅ by rw [zero_def, restrict_empty_eq], value_eq hp hx'] at h0
  obtain rfl : x' = x := IsFunction.unique h0 hx
  exact hnot y hpy (hy hsucc)

/-- A winning strategy `τ` for player II gives a uniformizing function: `F(x)` is the answer of `τ`
to the first move `x`. -/
lemma exists_uniformizing (hM : M ⊨ ZF) {R E τ : M} (hτ : IsStrategy τ R)
    (hwin : ∀ p, IsPlay p R → FollowsII τ p → ¬ p ε uniformizationPayoff R E) :
    ∃ D F : M, (∀ x, x ∈ D ↔ x ∈ R ∧ ∃ y ∈ R, ⟨x, y⟩ₖ ∈ E) ∧ F ∈ R ^ D ∧ F ⊆ E := by
  have hτ' : τ ∈ R ^ finSeq R := isStrategy_iff.1 hτ
  let D : M := {x ∈ R ; ∃ y ∈ R, ⟨x, y⟩ₖ ∈ E}
  have hD : ∀ x, x ∈ D ↔ x ∈ R ∧ ∃ y ∈ R, ⟨x, y⟩ₖ ∈ E := fun x => by simp [D]
  -- the finite sequence `⟨x⟩`
  have hseq : ∀ x ∈ R, ({⟨0, x⟩ₖ} : M) ∈ finSeq R := fun x hx => by
    refine mem_finSeq_iff.2 ⟨1, one_mem_ω, ?_⟩
    have := insert_mem_function (X := R) (n := 0) (s := ∅)
      (by simpa [zero_def] using mem_function.intro (by simp) (by simp)) hx
    simpa [one_eq_succ_zero] using this
  obtain ⟨F, hF, hFiff⟩ := exists_graph (X := D) (Y := R) (fun x => τ ‘ ({⟨0, x⟩ₖ} : M))
    (by definability) fun x hx => value_mem hτ' (hseq x ((hD x).1 hx).1)
  refine ⟨D, F, hD, hF, fun q hq => ?_⟩
  obtain ⟨x, hx, z, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hF q hq)
  obtain ⟨hxR, hsucc⟩ := (hD x).1 hx
  obtain rfl := ((hFiff _ _).1 hq).2
  obtain ⟨p, hp, hpx, hfol⟩ := exists_play hτ' zero_mem_ω hxR
  have hpA := hwin p (isPlay_iff.2 hp) fun w n hw hn hodd => by
    obtain rfl := isOmega_iff.1 hw
    exact followsAt_iff.2 ⟨p ‘ n, hfol n hn fun h => hodd (h ▸ isEvenNat_zero' hM),
      kpair_value_mem hp hn⟩
  -- the move of `τ` at stage `1` is `F(x)`
  have h1 : p ‘ 1 = τ ‘ ({⟨0, x⟩ₖ} : M) := by
    have hrestr : p ↾ (1 : M) = {⟨0, x⟩ₖ} := by
      have : IsFunction p := IsFunction.of_mem hp
      ext q
      simp only [mem_restrict_iff, mem_singleton_iff, one_def]
      constructor
      · rintro ⟨hq, k, rfl, y, rfl⟩
        rw [IsFunction.unique hq hpx]
      · rintro rfl
        exact ⟨hpx, 0, rfl, x, rfl⟩
    rw [← hrestr]
    exact (value_eq hτ' (hfol 1 one_mem_ω one_ne_zero)).symm
  by_contra hcon
  refine hpA (mem_uniformizationPayoff_iff.2 ⟨hp, x, hpx, hsucc, fun y hy => ?_⟩)
  rwa [← value_eq hp hy, h1]

end game

/-! ### The theorems -/

/-- **`AD_ℝ` implies Uniformization**, in every model of ZF. -/
theorem ADReal.uniformization (hM : M ⊨ ZF) (h : ADReal M) : Uniformization M := by
  intro R E hR
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  have hplays : ∀ p, p ε uniformizationPayoff R E → IsPlay p R := fun p hp =>
    isPlay_iff.2 (mem_uniformizationPayoff_iff.1 hp).1
  rcases h R hR _ hplays with ⟨σ, hσ, hwin⟩ | ⟨τ, hτ, hwin⟩
  · exact (not_winning_I hM hσ hwin).elim
  · obtain ⟨D, F, hD, hF, hFE⟩ := exists_uniformizing hM hτ hwin
    refine ⟨D, F, fun x => ?_, isFunc_iff.2 hF, fun x y hxy => ?_⟩
    · simp only [mem_iff_mem, app_iff]; exact hD x
    · exact app_iff.2 (hFE _ (app_iff.1 hxy))

/-- **Uniformization implies `DC_ℝ`**, in every model of ZF. -/
theorem Uniformization.dcReal (hM : M ⊨ ZF) (h : Uniformization M) : DCReal M := by
  intro R X E hR hXR ⟨a, ha⟩ hserial
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  simp only [mem_iff_mem, app_iff] at ha hserial
  -- uniformize the restriction of `E` to `X`
  let E' : M := {q ∈ E ; q ∈ X ×ˢ X}
  have hE' : ∀ x y, ⟨x, y⟩ₖ ∈ E' ↔ ⟨x, y⟩ₖ ∈ E ∧ x ∈ X ∧ y ∈ X := fun x y => by simp [E']
  obtain ⟨D, F, hD, hF, hFE⟩ := h R E' hR
  simp only [mem_iff_mem, app_iff, hE'] at hD hFE
  have hDX : D = X := by
    ext x
    rw [hD]
    constructor
    · rintro ⟨-, y, -, -, hx, -⟩; exact hx
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hserial x hx
      exact ⟨hXR x hx, y, hXR y hy, hxy, hx, hy⟩
  have hF' : F ∈ R ^ X := hDX ▸ isFunc_iff.1 hF
  have hFX : F ∈ X ^ X := by
    refine mem_function.intro (fun q hq => ?_) fun x hx => exists_unique_of_mem_function hF' x hx
    obtain ⟨x, -, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hF' q hq)
    simpa using (hFE x y hq).2
  -- iterate the uniformizing function
  obtain ⟨f, hf, -, hstep⟩ := exists_iterate hFX ha
  refine ⟨ω, f, isOmega_iff.2 rfl, isFunc_iff.2 hf, fun n s x y hn hs hx hy => ?_⟩
  obtain rfl := isSucc_iff.1 hs
  rw [app_iff] at hx hy ⊢
  have hxX : x ∈ X := (mem_of_mem_functions hf hx).2
  have hxy : y = F ‘ x := by rw [← value_eq hf hy, hstep n hn, value_eq hf hx]
  exact (hFE x y (hxy ▸ kpair_value_mem hFX hxX)).1

/-- **`AD_ℝ` implies `DC_ℝ`**, in every model of ZF. -/
theorem ADReal.dcReal (hM : M ⊨ ZF) (h : ADReal M) : DCReal M :=
  (h.uniformization hM).dcReal hM

end ADPlus
