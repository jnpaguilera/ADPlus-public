import Foundation.FirstOrder.SetTheory.NaturalNumberRec
import ADPlus.Dictionary

/-!
# Recursion along the `ω` of a model

Two constructions in an arbitrary model `M` of ZF. Both use recursion along the natural numbers of
`M`, which may be nonstandard, and both produce an element of `M`. No choice is used.

* `exists_iterate`: a function `F : X → X` in `M` can be iterated from any `a ∈ X`.
* `exists_play`: given a strategy `σ`, a stage `m` and a move `y`, there is a play whose move at
  stage `m` is `y` and which follows `σ` at every other stage.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Values of functions -/

lemma value_eq {F X Y x y : M} (hF : F ∈ Y ^ X) (h : ⟨x, y⟩ₖ ∈ F) : F ‘ x = y := by
  have : IsFunction F := IsFunction.of_mem hF
  ext z
  simp only [value, mem_sep_iff, mem_sUnion_iff]
  constructor
  · rintro ⟨-, w, hz, hw⟩
    rwa [IsFunction.unique h hw]
  · intro hz
    exact ⟨⟨y, mem_range_of_kpair_mem h, hz⟩, y, hz, h⟩

lemma kpair_value_mem {F X Y x : M} (hF : F ∈ Y ^ X) (hx : x ∈ X) : ⟨x, F ‘ x⟩ₖ ∈ F := by
  obtain ⟨y, -, hy⟩ := exists_of_mem_function hF x hx
  rwa [value_eq hF hy]

lemma value_mem {F X Y x : M} (hF : F ∈ Y ^ X) (hx : x ∈ X) : F ‘ x ∈ Y :=
  (mem_of_mem_functions hF (kpair_value_mem hF hx)).2

/-- The graph on `X` of an operation `r` definable in `M` is a function in `M`. -/
lemma exists_graph {X Y : M} (r : M → M) (hr : ℒₛₑₜ-function₁ r) (h : ∀ x ∈ X, r x ∈ Y) :
    ∃ f ∈ Y ^ X, ∀ x y, ⟨x, y⟩ₖ ∈ f ↔ x ∈ X ∧ y = r x := by
  let f : M := {p ∈ X ×ˢ Y ; ∃ x, p = ⟨x, r x⟩ₖ}
  have hf : ∀ x y, ⟨x, y⟩ₖ ∈ f ↔ x ∈ X ∧ y = r x := by
    intro x y
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair_iff]
    constructor
    · rintro ⟨⟨hx, -⟩, m, rfl, rfl⟩; exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, h x hx⟩, x, rfl, rfl⟩
  exact ⟨f, mem_function.intro (by simp [f]) fun x hx =>
    ⟨r x, (hf _ _).2 ⟨hx, rfl⟩, fun y hy => ((hf _ _).1 hy).2⟩, hf⟩

/-! ### Iteration -/

open NaturalNumberRec

/-- Recursion data for `r(0) = a`, `r(n + 1) = F(r(n))`. -/
def iterateBlueprint : Blueprint 2 where
  zero := “z a F. z = a”
  succ := “u z i a F. !value.dfn u F z”

noncomputable def iterateConstruction : Construction M iterateBlueprint where
  zero v := v 0
  succ v _ z := value (v 1) z
  zero_defined := .mk fun v => by simp [iterateBlueprint]
  succ_defined := .mk fun v => by simp [iterateBlueprint]

/-- A function `F : X → X` can be iterated from any `a ∈ X`: there is `f : ω → X` with `f(0) = a`
and `f(n + 1) = F(f(n))` for every `n`. -/
theorem exists_iterate {X F a : M} (hF : F ∈ X ^ X) (ha : a ∈ X) :
    ∃ f ∈ X ^ (ω : M), f ‘ 0 = a ∧ ∀ n ∈ (ω : M), f ‘ (succ n) = F ‘ (f ‘ n) := by
  let r : M → M := iterateConstruction.result ![a, F]
  have r_zero : r 0 = a := by simp [r, iterateConstruction]
  have r_succ : ∀ n ∈ (ω : M), r (succ n) = F ‘ (r n) := fun n hn => by
    simp [r, Construction.result_succ _ _ hn, iterateConstruction]
  have hr : ℒₛₑₜ-function₁ r := by
    change ℒₛₑₜ-relation (fun y n : M => y = r n)
    simp only [r, Construction.result_graph]
    definability
  have hmem : ∀ n ∈ (ω : M), r n ∈ X := by
    apply naturalNumber_induction
    · definability
    · rwa [r_zero]
    · intro n hn ih
      rw [r_succ n hn]
      exact value_mem hF ih
  obtain ⟨f, hf, hfr⟩ := exists_graph r hr hmem
  have hval : ∀ n ∈ (ω : M), f ‘ n = r n := fun n hn => value_eq hf ((hfr _ _).2 ⟨hn, rfl⟩)
  refine ⟨f, hf, by rw [hval 0 (by simp), r_zero], fun n hn => ?_⟩
  rw [hval _ (ω_succ_closed hn), hval n hn, r_succ n hn]

/-! ### Plays -/

/-- Recursion data for the finite sequences `r(0) = ∅`, `r(n + 1) = r(n) ∪ {⟨n, G(r(n))⟩}`. -/
def playBlueprint : Blueprint 1 where
  zero := “z G. !isEmpty z”
  succ := f“u z i G. u = !insert.dfn (!kpair.dfn i (!value.dfn G z)) z”

noncomputable def playConstruction : Construction M playBlueprint where
  zero _ := ∅
  succ v i z := insert ⟨i, (v 0) ‘ z⟩ₖ z
  zero_defined := .mk fun v => by simp [playBlueprint]
  succ_defined := .mk fun v => by simp [playBlueprint]

/-- Appending one value to a finite sequence. -/
lemma insert_mem_function {X n s y : M} (hs : s ∈ X ^ n) (hy : y ∈ X) :
    insert ⟨n, y⟩ₖ s ∈ X ^ succ n := by
  have hn : ∀ z, ⟨n, z⟩ₖ ∉ s := fun z h => mem_irrefl n (mem_of_mem_functions hs h).1
  refine mem_function.intro ?_ fun k hk => ?_
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · simp [hy]
    · exact prod_subset_prod_of_subset (by simp) (subset_refl X) p
        (subset_prod_of_mem_function hs p hp)
  · rcases mem_succ_iff.1 hk with rfl | hk
    · exact ⟨y, by simp, fun z hz => by simpa [hn] using hz⟩
    · obtain ⟨z, hz, huniq⟩ := exists_unique_of_mem_function hs k hk
      have hkn : k ≠ n := ne_of_mem hk
      exact ⟨z, by simp [hz], fun z' hz' => huniq z' (by simpa [hkn] using hz')⟩

/-- For every `G : X^{<ω} → X` there is `p ∈ X^ω` with `p(n) = G(p ↾ n)` for every `n`. -/
theorem exists_play_following {X G : M} (hG : G ∈ X ^ finSeq X) :
    ∃ p ∈ X ^ (ω : M), ∀ n ∈ (ω : M), p ↾ n ∈ finSeq X ∧ p ‘ n = G ‘ (p ↾ n) := by
  let r : M → M := playConstruction.result ![G]
  have r_zero : r 0 = ∅ := by simp [r, playConstruction]
  have r_succ : ∀ n ∈ (ω : M), r (succ n) = insert ⟨n, G ‘ (r n)⟩ₖ (r n) := fun n hn => by
    simp [r, Construction.result_succ _ _ hn, playConstruction]
  have hr : ℒₛₑₜ-function₁ r := by
    change ℒₛₑₜ-relation (fun y n : M => y = r n)
    simp only [r, Construction.result_graph]
    definability
  -- `r(n)` is a sequence of length `n`
  have hmem : ∀ n ∈ (ω : M), r n ∈ X ^ n := by
    apply naturalNumber_induction
    · definability
    · rw [r_zero, zero_def]
      exact mem_function.intro (by simp) (by simp)
    · intro n hn ih
      rw [r_succ n hn]
      exact insert_mem_function ih (value_mem hG (mem_finSeq_iff.2 ⟨n, hn, ih⟩))
  have hfin : ∀ n ∈ (ω : M), r n ∈ finSeq X := fun n hn => mem_finSeq_iff.2 ⟨n, hn, hmem n hn⟩
  obtain ⟨p, hp, hpr⟩ := exists_graph (X := (ω : M)) (Y := X) (fun n => G ‘ (r n))
    (by definability) fun n hn => value_mem hG (hfin n hn)
  -- `p ↾ n = r(n)`
  have hrestr : ∀ n ∈ (ω : M), p ↾ n = r n := by
    apply naturalNumber_induction
    · definability
    · rw [r_zero, zero_def, restrict_empty_eq]
    · intro n hn ih
      rw [r_succ n hn, ← ih]
      ext q
      simp only [mem_restrict_iff, mem_insert, mem_succ_iff]
      constructor
      · rintro ⟨hq, k, rfl | hk, y, rfl⟩
        · left; rw [((hpr _ _).1 hq).2, ih]
        · exact .inr ⟨hq, k, hk, y, rfl⟩
      · rintro (rfl | ⟨hq, k, hk, y, rfl⟩)
        · exact ⟨(hpr _ _).2 ⟨hn, by rw [ih]⟩, n, .inl rfl, _, rfl⟩
        · exact ⟨hq, k, .inr hk, y, rfl⟩
  refine ⟨p, hp, fun n hn => ?_⟩
  rw [hrestr n hn]
  exact ⟨hfin n hn, value_eq hp ((hpr _ _).2 ⟨hn, rfl⟩)⟩

/-- Given a strategy `σ`, a stage `m` and a move `y`, there is a play `p` with `p(m) = y` that
follows `σ` at every stage other than `m`. -/
theorem exists_play {X σ m y : M} (hσ : σ ∈ X ^ finSeq X) (hm : m ∈ (ω : M)) (hy : y ∈ X) :
    ∃ p ∈ X ^ (ω : M), ⟨m, y⟩ₖ ∈ p ∧
      ∀ n ∈ (ω : M), n ≠ m → ⟨p ↾ n, p ‘ n⟩ₖ ∈ σ := by
  -- `G` is the strategy that plays `y` at sequences of length `m` and agrees with `σ` elsewhere
  let G : M := {q ∈ finSeq X ×ˢ X ; ∃ s z, q = ⟨s, z⟩ₖ ∧
    ((domain s = m ∧ z = y) ∨ (domain s ≠ m ∧ ⟨s, z⟩ₖ ∈ σ))}
  have hGiff : ∀ s z, ⟨s, z⟩ₖ ∈ G ↔ (s ∈ finSeq X ∧ z ∈ X) ∧
      ((domain s = m ∧ z = y) ∨ (domain s ≠ m ∧ ⟨s, z⟩ₖ ∈ σ)) := by
    intro s z
    simp only [G, mem_sep_iff, kpair_mem_iff, kpair_iff]
    refine and_congr_right' ⟨?_, fun h => ⟨s, z, ⟨rfl, rfl⟩, h⟩⟩
    rintro ⟨s', z', ⟨rfl, rfl⟩, h⟩
    exact h
  have hG : G ∈ X ^ finSeq X := by
    refine mem_function.intro (by simp [G]) fun s hs => ?_
    by_cases hsm : domain s = m
    · exact ⟨y, (hGiff _ _).2 ⟨⟨hs, hy⟩, .inl ⟨hsm, rfl⟩⟩, fun z hz => by
        simpa [hsm] using ((hGiff _ _).1 hz).2⟩
    · refine ⟨σ ‘ s, (hGiff _ _).2 ⟨⟨hs, value_mem hσ hs⟩, .inr ⟨hsm, kpair_value_mem hσ hs⟩⟩,
        fun z hz => ?_⟩
      have : ⟨s, z⟩ₖ ∈ σ := by simpa [hsm] using ((hGiff _ _).1 hz).2
      exact (value_eq hσ this).symm
  obtain ⟨p, hp, hpG⟩ := exists_play_following hG
  have hdom : ∀ n ∈ (ω : M), domain (p ↾ n) = n := fun n hn => by
    rw [domain_restrict_eq, domain_eq_of_mem_function hp,
      inter_eq_right_of_subset (subset_omega_of_mem n hn)]
  have hmem : ∀ n ∈ (ω : M), ⟨p ↾ n, p ‘ n⟩ₖ ∈ G := fun n hn => by
    rw [(hpG n hn).2]
    exact kpair_value_mem hG (hpG n hn).1
  refine ⟨p, hp, ?_, fun n hn hnm => ?_⟩
  · have h : p ‘ m = y := by simpa [hdom m hm] using ((hGiff _ _).1 (hmem m hm)).2
    exact h ▸ kpair_value_mem hp hm
  · simpa [hdom n hn, hnm] using ((hGiff _ _).1 (hmem n hn)).2

end ADPlus
