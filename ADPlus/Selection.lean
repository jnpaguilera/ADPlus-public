import ADPlus.InnerModel
import ADPlus.RealCoding

/-!
# Selection functions

`g` is a *selection function* for a set `X` if it is a partial function sending a set `Y` and a real
`r` to an element of `Y`, such that every nonempty `Y ⊆ X` has a value for at least one `r`. So `g`
selects from each nonempty `Y ⊆ X` a nonempty subset of `Y` together with a parametrization by
reals. With this a choice from `Y` is reduced to the choice of a real.

If the bottom level `B` is an image of the reals, every set in `L(B)` has a selection function
(`exists_selection`). They are obtained by recursion along the levels. This is the form in which we
use that every element of `L(D, ℝ)` is definable from `D`, a real and ordinals: a nonempty `Y` is
first cut down by minimizing ordinals, and the remaining choice is that of a real.

No choice principle is used.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local aesop 6 (rule_sets := [Definability]) safe] Language.DefinableRel₅.comp

/-- `Y` and `X` have a common element. -/
def Meets (Y X : M) : Prop := ∃ z ∈ Y, z ∈ X

instance Meets.definable : ℒₛₑₜ-relation[M] Meets := by unfold Meets; definability

/-- `⟨⟨Y, r⟩, y⟩ ∈ g`: the value of `g` at the set `Y` and the real `r` is `y`. -/
def Sel (g Y r y : M) : Prop := ⟨⟨Y, r⟩ₖ, y⟩ₖ ∈ g

instance Sel.definable : ℒₛₑₜ-relation₄[M] Sel := by unfold Sel; definability

/-- `g` is a selection function for `X`. -/
structure IsSelection (g X : M) : Prop where
  unique : ∀ {Y r y y' : M}, Sel g Y r y → Sel g Y r y' → y = y'
  real : ∀ {Y r y : M}, Sel g Y r y → r ∈ (ω : M) ^ (ω : M)
  mem : ∀ {Y r y : M}, Sel g Y r y → y ∈ Y
  total : ∀ {Y : M}, Y ⊆ X → (∃ y, y ∈ Y) → ∃ r y, Sel g Y r y

lemma IsSelection.mono {g X X' : M} (h : IsSelection g X) (hX : X' ⊆ X) : IsSelection g X' where
  unique := h.unique
  real := h.real
  mem := h.mem
  total hY := h.total (subset_trans hY hX)

lemma isSelection_definable : ℒₛₑₜ-relation[M] IsSelection := by
  have : ℒₛₑₜ-relation[M] (fun g X =>
      (∀ Y r y y', Sel g Y r y → Sel g Y r y' → y = y') ∧
      (∀ Y r y, Sel g Y r y → r ∈ (ω : M) ^ (ω : M)) ∧ (∀ Y r y, Sel g Y r y → y ∈ Y) ∧
      ∀ Y, Y ⊆ X → (∃ y, y ∈ Y) → ∃ r y, Sel g Y r y) := by
    refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> definability
  exact this.of_iff fun v => ⟨fun h => ⟨fun _ _ _ _ => h.unique, fun _ _ _ => h.real,
    fun _ _ _ => h.mem, fun _ => h.total⟩, fun h => ⟨h.1 _ _ _ _, h.2.1 _ _ _, h.2.2.1 _ _ _,
    h.2.2.2 _⟩⟩

/-! ### From `S` to `S ∪ {S}` -/

/-- Selection from subsets `Y` of `S ∪ {S}`, given a selection function `g` for `S`: select from
`Y ∩ S` if this is nonempty, and select `S` otherwise. -/
def SelSucc (g S Y r y : M) : Prop :=
  (Meets Y S ∧ Sel g (Y ∩ S) r y) ∨
    (¬ Meets Y S ∧ S ∈ Y ∧ y = S ∧ r ∈ (ω : M) ^ (ω : M))

instance SelSucc.definable : ℒₛₑₜ-relation₅[M] SelSucc := by unfold SelSucc; definability

section succ

variable {g S : M} (hg : IsSelection g S)

include hg

lemma SelSucc.unique {Y r y y' : M} (h : SelSucc g S Y r y) (h' : SelSucc g S Y r y') : y = y' := by
  rcases h with ⟨hz, h⟩ | ⟨hz, -, rfl, -⟩ <;> rcases h' with ⟨hz', h'⟩ | ⟨hz', -, rfl, -⟩
  · exact hg.unique h h'
  · exact absurd hz hz'
  · exact absurd hz' hz
  · rfl

lemma SelSucc.mem {Y r y : M} (h : SelSucc g S Y r y) : y ∈ Y := by
  rcases h with ⟨-, h⟩ | ⟨-, h, rfl, -⟩
  · exact (mem_inter_iff.1 (hg.mem h)).1
  · exact h

lemma SelSucc.real {Y r y : M} (h : SelSucc g S Y r y) : r ∈ (ω : M) ^ (ω : M) := by
  rcases h with ⟨-, h⟩ | ⟨-, -, -, h⟩
  · exact hg.real h
  · exact h

lemma SelSucc.total {Y : M} (hY : Y ⊆ SetTheory.succ S) (hne : ∃ y, y ∈ Y) :
    ∃ r y, SelSucc g S Y r y := by
  by_cases hz : Meets Y S
  · obtain ⟨z, hzY, hzS⟩ := hz
    obtain ⟨r, y, h⟩ := hg.total (Y := Y ∩ S) (fun x hx => (mem_inter_iff.1 hx).2)
      ⟨z, mem_inter_iff.2 ⟨hzY, hzS⟩⟩
    exact ⟨r, y, .inl ⟨⟨z, hzY, hzS⟩, h⟩⟩
  · obtain ⟨y, hy⟩ := hne
    rcases mem_succ_iff.1 (hY y hy) with rfl | hyS
    · exact ⟨identity ω, y, .inr ⟨hz, hy, rfl, identity_mem_function ω⟩⟩
    · exact absurd ⟨y, hy, hyS⟩ hz

end succ

/-! ### From `S` to `step S` -/

/-- Those `x ∈ S ∪ {S}` for which some operation applied to `x` and some `y ∈ S ∪ {S}` has a value
in `Y`. -/
noncomputable def firstArgs (S Y : M) : M :=
  {x ∈ succ S ; ∃ y ∈ succ S, ∃ z ∈ Y, IsOp z x y}

/-- Those `y ∈ S ∪ {S}` for which some operation applied to `x` and `y` has a value in `Y`. -/
noncomputable def secondArgs (S Y x : M) : M := {y ∈ succ S ; ∃ z ∈ Y, IsOp z x y}

lemma mem_firstArgs_iff {S Y x : M} :
    x ∈ firstArgs S Y ↔ x ∈ succ S ∧ ∃ y ∈ succ S, ∃ z ∈ Y, IsOp z x y := by
  simp only [firstArgs, mem_sep_iff]

lemma mem_secondArgs_iff {S Y x y : M} :
    y ∈ secondArgs S Y x ↔ y ∈ succ S ∧ ∃ z ∈ Y, IsOp z x y := by
  simp only [secondArgs, mem_sep_iff]

instance firstArgs_definable : ℒₛₑₜ-function₂[M] firstArgs := by
  have : ℒₛₑₜ-relation₃[M] (fun a S Y => ∀ x, x ∈ a ↔
      x ∈ succ S ∧ ∃ y ∈ succ S, ∃ z ∈ Y, IsOp z x y) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_firstArgs_iff]
  exact Iff.rfl

instance secondArgs_definable : ℒₛₑₜ-function₃[M] secondArgs := by
  have : ℒₛₑₜ-relation₄[M] (fun a S Y x => ∀ y, y ∈ a ↔ y ∈ succ S ∧ ∃ z ∈ Y, IsOp z x y) := by
    definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_secondArgs_iff]
  exact Iff.rfl

open Classical in
/-- The first value in `Y` of the nine operations at `x`, `y`. -/
noncomputable def firstValue (Y x y : M) : M :=
  if x ∈ Y then x else if doubleton x y ∈ Y then doubleton x y else if ⋃ˢ x ∈ Y then ⋃ˢ x else
  if x \ y ∈ Y then x \ y else if x ×ˢ y ∈ Y then x ×ˢ y else if domain x ∈ Y then domain x else
  if sndOp x y ∈ Y then sndOp x y else if liftOp x y ∈ Y then liftOp x y else memOp x y

lemma firstValue_mem {Y x y : M} (h : ∃ z ∈ Y, IsOp z x y) : firstValue Y x y ∈ Y := by
  obtain ⟨z, hz, h⟩ := h
  unfold firstValue
  split_ifs <;> try assumption
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | contradiction | assumption

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
open Classical in
lemma ite_mem_definable (f : M → M → M) (hf : ℒₛₑₜ-function₂ f) (k : M → M → M → M)
    (hk : ℒₛₑₜ-function₃ k) :
    ℒₛₑₜ-function₃ (fun Y x y : M => if f x y ∈ Y then f x y else k Y x y) := by
  change ℒₛₑₜ-relation₄ (fun z Y x y : M => z = if f x y ∈ Y then f x y else k Y x y)
  simp only [eq_ite_iff]
  definability

instance firstValue_definable : ℒₛₑₜ-function₃[M] firstValue := by
  unfold firstValue
  refine ite_mem_definable (fun x _ => x) (by definability) _ ?_
  refine ite_mem_definable doubleton (by definability) _ ?_
  refine ite_mem_definable (fun x _ => ⋃ˢ x) (by definability) _ ?_
  refine ite_mem_definable (fun x y => x \ y) (by definability) _ ?_
  refine ite_mem_definable (fun x y => SetTheory.prod x y) (by definability) _ ?_
  refine ite_mem_definable (fun x _ => domain x) (by definability) _ ?_
  refine ite_mem_definable sndOp (by definability) _ ?_
  refine ite_mem_definable liftOp (by definability) _ ?_
  definability

/-- Selection from sets `Y` meeting `step S`, given a selection function `g` for `S`. Two reals are
used to select arguments `x`, `y` of an operation with a value in `Y`. -/
def SelStep (j g S Y r z : M) : Prop :=
  ∃ x y, SelSucc g S (firstArgs S Y) (nth j r 0) x ∧
    SelSucc g S (secondArgs S Y x) (nth j r 1) y ∧ z = firstValue Y x y

/-- `SelStep` with its last three arguments combined into one, for the definability tactic. -/
def SelStepCode (j g S p : M) : Prop := ∃ Y r z, p = ⟨⟨Y, r⟩ₖ, z⟩ₖ ∧ SelStep j g S Y r z

instance SelStepCode.definable : ℒₛₑₜ-relation₄[M] SelStepCode := by
  unfold SelStepCode SelStep
  refine .exs (.exs (.exs (.and ?_ (.exs (.exs (.and ?_ (.and ?_ ?_))))))) <;> definability

section step

variable {j g S : M} (hj : IsCoding j) (hg : IsSelection g S)

include hg

lemma SelStep.unique {Y r z z' : M} (h : SelStep j g S Y r z) (h' : SelStep j g S Y r z') :
    z = z' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  obtain ⟨x', y', hx', hy', rfl⟩ := h'
  obtain rfl := hx.unique hg hx'
  rw [hy.unique hg hy']

lemma SelStep.mem {Y r z : M} (h : SelStep j g S Y r z) : z ∈ Y := by
  obtain ⟨x, y, -, hy, rfl⟩ := h
  exact firstValue_mem (mem_secondArgs_iff.1 (hy.mem hg)).2

include hj

lemma SelStep.total {Y : M} (hne : Meets Y (step S)) :
    ∃ r ∈ (ω : M) ^ (ω : M), ∃ z, SelStep j g S Y r z := by
  obtain ⟨z, hzY, hz⟩ := hne
  obtain ⟨x, hx, y, hy, h⟩ := mem_step_iff.1 hz
  obtain ⟨a, x', hx'⟩ := SelSucc.total hg (Y := firstArgs S Y)
    (fun u hu => (mem_firstArgs_iff.1 hu).1) ⟨x, mem_firstArgs_iff.2 ⟨hx, y, hy, z, hzY, h⟩⟩
  obtain ⟨-, y₁, hy₁, z₁, hz₁, h₁⟩ := mem_firstArgs_iff.1 (hx'.mem hg)
  obtain ⟨b, y', hy'⟩ := SelSucc.total hg (Y := secondArgs S Y x')
    (fun u hu => (mem_secondArgs_iff.1 hu).1) ⟨y₁, mem_secondArgs_iff.2 ⟨hy₁, z₁, hz₁, h₁⟩⟩
  obtain ⟨r, hr, h₀, h₁, -⟩ := exists_code₃ hj (hx'.real hg) (hy'.real hg) (hy'.real hg)
  exact ⟨r, hr, _, x', y', by rwa [h₀], by rwa [h₁], rfl⟩

end step

/-! ### Recursion along the levels -/

/-- One step of the recursion. Here `f` is the function assigning to each `β < α = dom f` a
selection function for the level `S(β)`, and `b` is a partial function from the reals onto `B`. A
set `Y` that meets `B` is treated with `b`; otherwise the least `β` is used for which `Y` meets
`step (S(β))`. The triple `⟨⟨Y, r⟩, z⟩` is written `p`. -/
def SelRec (B b j f p : M) : Prop :=
  (∃ Y r z, p = ⟨⟨Y, r⟩ₖ, z⟩ₖ ∧ z ∈ Y ∧ z ∈ B ∧ ⟨r, z⟩ₖ ∈ b) ∨
    ∃ β g Y, (∃ q, p = ⟨⟨Y, q⟩ₖ, kpair.π₂ p⟩ₖ) ∧ ¬ Meets Y B ∧ ⟨β, g⟩ₖ ∈ f ∧
      Meets Y (step (level B β)) ∧ (∀ γ ∈ β, ¬ Meets Y (step (level B γ))) ∧
      SelStepCode j g (level B β) p

instance SelRec.definable : ℒₛₑₜ-relation₅[M] SelRec := by
  unfold SelRec
  refine .or ?_ (.exs (.exs (.exs (.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))))))) <;>
    definability

/-- The set of triples in which the recursion takes place. -/
noncomputable def selDom (B α : M) : M :=
  SetTheory.prod (SetTheory.prod (℘ (level B α)) ((ω : M) ^ (ω : M))) (level B α)

instance selDom_definable : ℒₛₑₜ-function₂[M] selDom := by unfold selDom; definability

/-- The recursion step as an operation on sets. -/
noncomputable def selMap (B b j f : M) : M := {p ∈ selDom B (domain f) ; SelRec B b j f p}

lemma mem_selMap_iff {B b j f p : M} :
    p ∈ selMap B b j f ↔ p ∈ selDom B (domain f) ∧ SelRec B b j f p := by
  simp only [selMap, mem_sep_iff]

lemma selMap_definable (B b j : M) : ℒₛₑₜ-function₁ (selMap B b j) := by
  have : ℒₛₑₜ-relation (fun y f => ∀ p, p ∈ y ↔ p ∈ selDom B (domain f) ∧ SelRec B b j f p) := by
    definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_selMap_iff]
  exact Iff.rfl

lemma selRec_iff {B b j f Y r z : M} : SelRec B b j f ⟨⟨Y, r⟩ₖ, z⟩ₖ ↔
    (z ∈ Y ∧ z ∈ B ∧ ⟨r, z⟩ₖ ∈ b) ∨ ∃ β g, ¬ Meets Y B ∧ ⟨β, g⟩ₖ ∈ f ∧
      Meets Y (step (level B β)) ∧ (∀ γ ∈ β, ¬ Meets Y (step (level B γ))) ∧
      SelStep j g (level B β) Y r z := by
  unfold SelRec SelStepCode
  constructor
  · rintro (⟨Y', r', z', h, h'⟩ | ⟨β, g, Y', ⟨q, h⟩, h₁, h₂, h₃, h₄, Y'', r'', z'', h', h₅⟩)
    · obtain ⟨h₀, rfl⟩ := kpair_iff.1 h
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₀
      exact .inl h'
    · obtain ⟨rfl, -⟩ := kpair_iff.1 (kpair_iff.1 h).1
      obtain ⟨h₀, rfl⟩ := kpair_iff.1 h'
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₀
      exact .inr ⟨β, g, h₁, h₂, h₃, h₄, h₅⟩
  · rintro (h | ⟨β, g, h₁, h₂, h₃, h₄, h₅⟩)
    · exact .inl ⟨Y, r, z, rfl, h⟩
    · exact .inr ⟨β, g, Y, ⟨r, by simp⟩, h₁, h₂, h₃, h₄, Y, r, z, rfl, h₅⟩

/-- If the bottom level `B` is an image of the reals, every level has a selection function. -/
theorem exists_selection_level {B : M} (hB : IsRealImage B) {α : M} (hα : IsOrdinal α) :
    ∃ g : M, IsSelection g (level B α) := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨b, hb, hbd, hbr⟩ := hB
  let G : M → M := Replacement.transfiniteRec (selMap B b j) (selMap_definable B b j)
  have hGd : ℒₛₑₜ-function₁ G := Replacement.transfiniteRec_definable _
  -- the recursion equation
  have hG : ∀ α : Ordinal M, ∀ Y r z, Sel (G α.val) Y r z ↔
      (Y ⊆ level B α.val ∧ r ∈ (ω : M) ^ (ω : M) ∧ z ∈ level B α.val) ∧
        ((z ∈ Y ∧ z ∈ B ∧ ⟨r, z⟩ₖ ∈ b) ∨ ∃ β ∈ α.val, ¬ Meets Y B ∧
          Meets Y (step (level B β)) ∧ (∀ γ ∈ β, ¬ Meets Y (step (level B γ))) ∧
          SelStep j (G β) (level B β) Y r z) := by
    intro α Y r z
    have hdom : domain (repl (fun β ↦ ⟨β, G β⟩ₖ) (by definability) α.val) = α.val := by
      ext x
      simp only [mem_domain_iff, repl_spec, kpair_iff]
      exact ⟨fun ⟨_, β, hβ, hx, _⟩ => hx ▸ hβ, fun hx => ⟨_, x, hx, rfl, rfl⟩⟩
    rw [Sel, show G α.val = _ from Replacement.transfiniteRec_spec _ _ α, mem_selMap_iff, hdom,
      selRec_iff]
    refine and_congr ?_ (or_congr_right ?_)
    · exact kpair_mem_iff.trans
        ((and_congr_left' (kpair_mem_iff.trans (and_congr_left' mem_power_iff))).trans and_assoc)
    · simp only [repl_spec, kpair_iff]
      constructor
      · rintro ⟨β, g, h₁, ⟨β', hβ', rfl, rfl⟩, h₂⟩
        exact ⟨β, hβ', h₁, h₂⟩
      · rintro ⟨β, hβ, h₁, h₂⟩
        exact ⟨β, _, h₁, ⟨β, hβ, rfl, rfl⟩, h₂⟩
  suffices h : ∀ α : Ordinal M, IsSelection (G α.val) (level B α.val) from
    ⟨_, h (IsOrdinal.toOrdinal α)⟩
  apply transfinite_induction (P := fun α => IsSelection (G α) (level B α))
  · have := isSelection_definable (M := M)
    clear * - this hGd
    definability
  · intro α ih
    have ih' : ∀ β ∈ α.val, IsSelection (G β) (level B β) := fun β hβ =>
      ih ⟨β, IsOrdinal.of_mem hβ⟩ hβ
    refine ⟨fun {Y r z z'} h h' => ?_, fun {Y r z} h => ((hG α Y r z).1 h).1.2.1,
      fun {Y r z} h => ?_, fun {Y} hY hne => ?_⟩
    · rcases ((hG α _ _ _).1 h).2 with ⟨hz, hzB, h⟩ | ⟨β, hβ, hB, hm, hmin, h⟩ <;>
      rcases ((hG α _ _ _).1 h').2 with ⟨hz', hzB', h'⟩ | ⟨β', hβ', hB', hm', hmin', h'⟩
      · exact IsFunction.unique h h'
      · exact absurd ⟨z, hz, hzB⟩ hB'
      · exact absurd ⟨z', hz', hzB'⟩ hB
      · have : IsOrdinal β := IsOrdinal.of_mem hβ
        have : IsOrdinal β' := IsOrdinal.of_mem hβ'
        rcases IsOrdinal.mem_trichotomy (α := β) (β := β') with hlt | rfl | hlt
        · exact absurd hm (hmin' β hlt)
        · exact SelStep.unique (ih' β hβ) h h'
        · exact absurd hm' (hmin β' hlt)
    · rcases ((hG α _ _ _).1 h).2 with ⟨hz, -, -⟩ | ⟨β, hβ, -, -, -, h⟩
      · exact hz
      · exact SelStep.mem (ih' β hβ) h
    · by_cases hYB : Meets Y B
      · obtain ⟨z, hzY, hzB⟩ := hYB
        obtain ⟨r, hr⟩ := mem_range_iff.1 (hbr z hzB)
        exact ⟨r, z, (hG α _ _ _).2 ⟨⟨hY, hbd r (mem_domain_of_kpair_mem hr), hY z hzY⟩,
          .inl ⟨hzY, hzB, hr⟩⟩⟩
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨β₀, hβ₀, hzβ₀⟩ : ∃ β ∈ α.val, z ∈ step (level B β) := by
          rcases (mem_level_iff α.ordinal).1 (hY z hz) with h | h
          · exact absurd ⟨z, hz, h⟩ hYB
          · exact h
        have hβ₀o : IsOrdinal β₀ := IsOrdinal.of_mem hβ₀
        obtain ⟨β, ⟨hβ, hm, hmin⟩, -⟩ := exists_least_ordinal
          (fun β => Meets Y (step (level B β))) (by clear * -; definability)
          ⟨β₀, hβ₀o, z, hz, hzβ₀⟩
        have hβα : β ∈ α.val := by
          rcases IsOrdinal.mem_trichotomy (α := β) (β := β₀) with h | rfl | h
          · exact α.ordinal.transitive _ hβ₀ _ h
          · exact hβ₀
          · exact absurd ⟨z, hz, hzβ₀⟩ (hmin β₀ h)
        obtain ⟨r, hr, w, hw⟩ := SelStep.total hj (ih' β hβα) hm
        have hwY := SelStep.mem (ih' β hβα) hw
        exact ⟨r, w, (hG α _ _ _).2 ⟨⟨hY, hr, hY w hwY⟩, .inr ⟨β, hβα, hYB, hm, hmin, hw⟩⟩⟩
/-- **Selection functions in `L(B)`.** If the bottom level `B` is an image of the reals, every set
of elements of `L(B)` has a selection function. -/
theorem exists_selection {B X : M} (hB : IsRealImage B) (hX : ∀ x ∈ X, InL B x) :
    ∃ g : M, IsSelection g X := by
  obtain ⟨α, hα, h⟩ := exists_level_coll B X (fun e x => x = e) (by definability)
    fun e he => ⟨e, hX e he, rfl⟩
  obtain ⟨g, hg⟩ := exists_selection_level hB hα
  exact ⟨g, hg.mono fun x hx => by obtain ⟨y, hy, rfl⟩ := h x hx; exact hy⟩

/-- If `V = L(D, ℝ)` for a set `D` of reals, then every set has a selection function. -/
theorem exists_selection_of_inLReal {D : M} (hD : D ⊆ (ω : M) ^ (ω : M))
    (hV : ∀ x, InLReal D ((ω : M) ^ (ω : M)) x) (X : M) : ∃ g : M, IsSelection g X :=
  exists_selection (isRealImage_transClosure hD) fun x _ => inLReal_iff.1 (hV x)

end ADPlus
