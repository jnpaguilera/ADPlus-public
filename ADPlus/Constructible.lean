import Foundation.FirstOrder.SetTheory.TransitiveClosure
import Foundation.FirstOrder.SetTheory.Recursion.Blueprint
import ADPlus.Dictionary

/-!
# The inner model `L(D, ℝ)`

Everything takes place in an arbitrary model `M` of ZF, which may be ill-founded. For a set `B`, the
hierarchy over `B` is defined by recursion on the ordinals of `M`:

  `S(α) = B ∪ ⋃ {step (S(β)) : β < α}`,

where `step s` consists of all values `F(x, y)` with `x, y ∈ s ∪ {s}`, for the following nine
operations `F` (`IsOp`):

  `x`, `{x, y}`, `⋃ x`, `x \ y`, `x × y`, `dom x`,
  `{⟨⟨a, b⟩, b⟩ : a ∈ x, b ∈ y}`,
  `{⟨⟨a, b⟩, c⟩ : ⟨a, c⟩ ∈ x, b ∈ y}`,
  `{a : ∃ b c, ⟨a, b⟩ ∈ x, ⟨a, c⟩ ∈ y, b ∈ c}`.

`L(B)` is the union of the `S(α)`, and `L(D, ℝ)` is `L(B)` for the transitive closure `B` of
`{D, ℝ}`.

This is a variant of Jensen's `S`-hierarchy. Its levels differ from those obtained by taking
definable subsets (Jech, *Set Theory*, (13.24)), but its union is the same class: the least
transitive class that contains `D`, `ℝ` and all ordinals and satisfies ZF (Jech, p. 193). The
operations play the role of Gödel's operations (Jech, Definition 13.6). They were chosen so that the
sets of finite sequences defined by formulas are easily obtained from them.

`Inner N` is the class `N` regarded as a structure of its own.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

section
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The operations -/

/-- `{⟨⟨a, b⟩, b⟩ : a ∈ x, b ∈ y}`: the second projection on `x × y`. -/
noncomputable def sndOp (x y : M) : M := {p ∈ (x ×ˢ y) ×ˢ y ; ∃ a b, p = ⟨⟨a, b⟩ₖ, b⟩ₖ}

lemma mem_sndOp_iff {x y p : M} : p ∈ sndOp x y ↔ ∃ a ∈ x, ∃ b ∈ y, p = ⟨⟨a, b⟩ₖ, b⟩ₖ := by
  simp only [sndOp, mem_sep_iff]
  constructor
  · rintro ⟨h, a, b, rfl⟩
    simp only [kpair_mem_iff] at h
    exact ⟨a, h.1.1, b, h.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨by simp [ha, hb], a, b, rfl⟩

def sndOp.dfn : SetTheorySemisentence 3 :=
  f“r x y. ∀ p, p ∈ r ↔ ∃ a ∈ x, ∃ b ∈ y, p = !kpair.dfn (!kpair.dfn a b) b”

instance sndOp.defined : ℒₛₑₜ-function₂[M] sndOp via sndOp.dfn :=
  ⟨fun v ↦ by simp [sndOp.dfn, mem_ext_iff (x := v 0), mem_sndOp_iff]⟩

instance sndOp.definable : ℒₛₑₜ-function₂[M] sndOp := sndOp.defined.to_definable

/-- `{⟨⟨a, b⟩, c⟩ : ⟨a, c⟩ ∈ x, b ∈ y}`: the relation `x` with an irrelevant argument in `y`
added. -/
noncomputable def liftOp (x y : M) : M :=
  {p ∈ (domain x ×ˢ y) ×ˢ range x ; ∃ a b c, ⟨a, c⟩ₖ ∈ x ∧ p = ⟨⟨a, b⟩ₖ, c⟩ₖ}

lemma mem_liftOp_iff {x y p : M} :
    p ∈ liftOp x y ↔ ∃ a, ∃ b ∈ y, ∃ c, ⟨a, c⟩ₖ ∈ x ∧ p = ⟨⟨a, b⟩ₖ, c⟩ₖ := by
  simp only [liftOp, mem_sep_iff]
  constructor
  · rintro ⟨h, a, b, c, hac, rfl⟩
    simp only [kpair_mem_iff] at h
    exact ⟨a, b, h.1.2, c, hac, rfl⟩
  · rintro ⟨a, b, hb, c, hac, rfl⟩
    exact ⟨by simp [hb, mem_domain_of_kpair_mem hac, mem_range_of_kpair_mem hac], a, b, c, hac, rfl⟩

def liftOp.dfn : SetTheorySemisentence 3 :=
  f“r x y. ∀ p, p ∈ r ↔ ∃ a, ∃ b ∈ y, ∃ c, !kpair.dfn a c ∈ x ∧ p = !kpair.dfn (!kpair.dfn a b) c”

instance liftOp.defined : ℒₛₑₜ-function₂[M] liftOp via liftOp.dfn :=
  ⟨fun v ↦ by simp [liftOp.dfn, mem_ext_iff (x := v 0), mem_liftOp_iff]⟩

instance liftOp.definable : ℒₛₑₜ-function₂[M] liftOp := liftOp.defined.to_definable

/-- `{a : ∃ b c, ⟨a, b⟩ ∈ x, ⟨a, c⟩ ∈ y, b ∈ c}`. -/
noncomputable def memOp (x y : M) : M :=
  {a ∈ domain x ; ∃ b c, ⟨a, b⟩ₖ ∈ x ∧ ⟨a, c⟩ₖ ∈ y ∧ b ∈ c}

lemma mem_memOp_iff {x y a : M} :
    a ∈ memOp x y ↔ ∃ b c, ⟨a, b⟩ₖ ∈ x ∧ ⟨a, c⟩ₖ ∈ y ∧ b ∈ c := by
  simp only [memOp, mem_sep_iff, and_iff_right_iff_imp]
  rintro ⟨b, c, h, -⟩
  exact mem_domain_of_kpair_mem h

def memOp.dfn : SetTheorySemisentence 3 :=
  f“r x y. ∀ a, a ∈ r ↔ ∃ b c, !kpair.dfn a b ∈ x ∧ !kpair.dfn a c ∈ y ∧ b ∈ c”

instance memOp.defined : ℒₛₑₜ-function₂[M] memOp via memOp.dfn :=
  ⟨fun v ↦ by simp [memOp.dfn, mem_ext_iff (x := v 0), mem_memOp_iff]⟩

instance memOp.definable : ℒₛₑₜ-function₂[M] memOp := memOp.defined.to_definable

/-- `z` is the value at `(x, y)` of one of the nine operations. -/
def IsOp (z x y : M) : Prop :=
  z = x ∨ z = doubleton x y ∨ z = ⋃ˢ x ∨ z = x \ y ∨ z = x ×ˢ y ∨ z = domain x ∨
    z = sndOp x y ∨ z = liftOp x y ∨ z = memOp x y

def IsOp.dfn : SetTheorySemisentence 3 :=
  “z x y. z = x ∨ !doubleton.dfn z x y ∨ !sUnion.dfn z x ∨ !sdiff.dfn z x y ∨ !prod.dfn z x y ∨
    !domain.dfn z x ∨ !sndOp.dfn z x y ∨ !liftOp.dfn z x y ∨ !memOp.dfn z x y”

instance IsOp.defined : ℒₛₑₜ-relation₃[M] IsOp via IsOp.dfn :=
  ⟨fun v ↦ by simp [IsOp.dfn, IsOp]⟩

instance IsOp.definable : ℒₛₑₜ-relation₃[M] IsOp := IsOp.defined.to_definable

/-! ### One step -/

lemma opImage_exists (F : M → M → M) (hF : ℒₛₑₜ-function₂ F) (s : M) :
    ∃ t : M, ∀ z, z ∈ t ↔ ∃ x ∈ s, ∃ y ∈ s, z = F x y := by
  obtain ⟨t, ht⟩ := replacement_exists (s ×ˢ s) (fun p => F (kpair.π₁ p) (kpair.π₂ p))
    (by definability)
  refine ⟨t, fun z => (ht z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 hp
    exact ⟨x, hx, y, hy, by simp⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨x, y⟩ₖ, by simp [hx, hy], by simp⟩

lemma step_existsUnique (s : M) :
    ∃! t : M, ∀ z, z ∈ t ↔ ∃ x ∈ succ s, ∃ y ∈ succ s, IsOp z x y := by
  obtain ⟨t₀, h₀⟩ := opImage_exists (fun x _ : M => x) (by definability) (succ s)
  obtain ⟨t₁, h₁⟩ := opImage_exists (doubleton : M → M → M) (by definability) (succ s)
  obtain ⟨t₂, h₂⟩ := opImage_exists (fun x _ : M => ⋃ˢ x) (by definability) (succ s)
  obtain ⟨t₃, h₃⟩ := opImage_exists (fun x y : M => x \ y) (by definability) (succ s)
  obtain ⟨t₄, h₄⟩ := opImage_exists (fun x y : M => x ×ˢ y) (by definability) (succ s)
  obtain ⟨t₅, h₅⟩ := opImage_exists (fun x _ : M => domain x) (by definability) (succ s)
  obtain ⟨t₆, h₆⟩ := opImage_exists (sndOp : M → M → M) (by definability) (succ s)
  obtain ⟨t₇, h₇⟩ := opImage_exists (liftOp : M → M → M) (by definability) (succ s)
  obtain ⟨t₈, h₈⟩ := opImage_exists (memOp : M → M → M) (by definability) (succ s)
  refine ExistsUnique.intro (t₀ ∪ (t₁ ∪ (t₂ ∪ (t₃ ∪ (t₄ ∪ (t₅ ∪ (t₆ ∪ (t₇ ∪ t₈)))))))) ?_ ?_
  · intro z
    simp only [mem_union_iff, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, IsOp, ← exists_or, ← and_or_left]
  · intro t ht
    ext z
    rw [ht]
    simp only [mem_union_iff, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, IsOp, ← exists_or, ← and_or_left]

/-- One step of the hierarchy: the values of the operations at members of `s ∪ {s}`. -/
noncomputable def step (s : M) : M := Classical.choose! (step_existsUnique s)

lemma mem_step_iff {s z : M} : z ∈ step s ↔ ∃ x ∈ succ s, ∃ y ∈ succ s, IsOp z x y :=
  Classical.choose!_spec (step_existsUnique s) z

def step.dfn : SetTheorySemisentence 2 :=
  f“t s. ∀ z, z ∈ t ↔ ∃ x ∈ !succ.dfn s, ∃ y ∈ !succ.dfn s, !IsOp.dfn z x y”

instance step.defined : ℒₛₑₜ-function₁[M] step via step.dfn :=
  ⟨fun v ↦ by simp [step.dfn, mem_ext_iff (x := v 0), mem_step_iff]⟩

instance step.definable : ℒₛₑₜ-function₁[M] step := step.defined.to_definable

lemma mem_step_of_isOp {s x y z : M} (hx : x ∈ succ s) (hy : y ∈ succ s) (h : IsOp z x y) :
    z ∈ step s := mem_step_iff.2 ⟨x, hx, y, hy, h⟩

lemma succ_subset_step (s : M) : succ s ⊆ step s := fun _ hx =>
  mem_step_of_isOp hx hx (.inl rfl)

/-! ### The hierarchy -/

/-- Recursion data for `S(α) = B ∪ ⋃ {step (S(β)) : β < α}`. -/
def levelBlueprint : Recursion.Blueprint 1 where
  graph := f“u f B. ∀ z, z ∈ u ↔ z ∈ B ∨ ∃ y ∈ !range.dfn f, z ∈ !step.dfn y”

/-- `B ∪ ⋃ {step y : y ∈ ran f}` -/
noncomputable def levelMap (B f : M) : M := B ∪ ⋃ˢ (repl step (by definability) (range f))

lemma mem_levelMap_iff {B f z : M} : z ∈ levelMap B f ↔ z ∈ B ∨ ∃ y ∈ range f, z ∈ step y := by
  simp only [levelMap, mem_union_iff, mem_sUnion_iff, repl_spec]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩; exact ⟨y, hy, hz⟩
  · rintro ⟨y, hy, hz⟩; exact ⟨_, ⟨y, hy, rfl⟩, hz⟩

noncomputable def levelConstruction : Recursion.Construction M levelBlueprint where
  map v f := levelMap (v 0) f
  map_defined := ⟨fun v ↦ by simp [levelBlueprint, mem_ext_iff (x := v 0), mem_levelMap_iff]⟩

/-- The level `S(α)` of the constructible hierarchy over the set `B`. -/
noncomputable def level (B α : M) : M := levelConstruction.result ![B] α

instance level.definable : ℒₛₑₜ-function₂[M] level := by
  have h := (levelConstruction (M := M)).result_defined.to_definable
  have := Language.Definable.retraction h (n := 3) ![0, 2, 1]
  refine this.of_iff fun v => ?_
  simp [level, Matrix.vec_single_eq_const]

/-- `S(α) = B ∪ ⋃ {step (S(β)) : β < α}`: thus `S(0) = B`, `S(α + 1) = step (S(α))`, and unions are
taken at limits. -/
lemma mem_level_iff {B α z : M} (hα : IsOrdinal α) :
    z ∈ level B α ↔ z ∈ B ∨ ∃ β ∈ α, z ∈ step (level B β) := by
  obtain ⟨f, hf, hlh, hmem⟩ := levelConstruction.result_spec_of_isOrdinal ![B] α
  have hval : level B α = levelMap B (f ↾ α) :=
    (hf.2 α (by rw [hlh]; exact mem_succ_self α) _).1 hmem
  rw [hval, mem_levelMap_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨β, hβ⟩ := mem_range_iff.1 hy
    obtain ⟨hβf, hβα⟩ := kpair_mem_restrict_iff.1 hβ
    exact ⟨β, hβα, by rwa [level, ← levelConstruction.result_eq_of_mem ![B] β hf hβf]⟩
  · rintro ⟨β, hβ, hz⟩
    have hdom : β ∈ domain f := by
      rw [hf.1.domain_eq, hlh]; exact mem_succ_iff.2 (.inr hβ)
    obtain ⟨y, hy⟩ := mem_domain_iff.1 hdom
    refine ⟨y, mem_range_iff.2 ⟨β, kpair_mem_restrict_iff.2 ⟨hy, hβ⟩⟩, ?_⟩
    rwa [levelConstruction.result_eq_of_mem ![B] β hf hy]

attribute [irreducible] step level

lemma base_subset_level {B α : M} (hα : IsOrdinal α) : B ⊆ level B α := fun _ hx =>
  (mem_level_iff hα).2 (.inl hx)

lemma step_level_subset {B α β : M} (hα : IsOrdinal α) (hβ : β ∈ α) :
    step (level B β) ⊆ level B α := fun _ hx => (mem_level_iff hα).2 (.inr ⟨β, hβ, hx⟩)

lemma level_subset_of_mem {B α β : M} (hα : IsOrdinal α) (hβ : β ∈ α) :
    level B β ⊆ level B α := fun x hx =>
  step_level_subset hα hβ x (succ_subset_step _ x (mem_succ_iff.2 (.inr hx)))

lemma level_mem_level {B α β : M} (hα : IsOrdinal α) (hβ : β ∈ α) : level B β ∈ level B α :=
  step_level_subset hα hβ _ (succ_subset_step _ _ (mem_succ_self _))

/-- `x ∈ L(B) = ⋃ {S(α) : α an ordinal}`, where `B` is the bottom level. -/
def InL (B x : M) : Prop := ∃ α, IsOrdinal α ∧ x ∈ level B α

instance InL.definable : ℒₛₑₜ-relation[M] InL := by unfold InL; definability

lemma InL.of_mem_base {B x : M} (hx : x ∈ B) : InL B x :=
  ⟨∅, IsOrdinal.empty, base_subset_level IsOrdinal.empty x hx⟩

lemma inL_level {B α : M} (hα : IsOrdinal α) : InL B (level B α) :=
  ⟨succ α, hα.succ, level_mem_level hα.succ (mem_succ_self α)⟩

/-- Two members of `L(B)` lie in a common level. -/
lemma InL.common {B x y : M} (hx : InL B x) (hy : InL B y) :
    ∃ α, IsOrdinal α ∧ x ∈ level B α ∧ y ∈ level B α := by
  obtain ⟨α, hα, hxα⟩ := hx
  obtain ⟨β, hβ, hyβ⟩ := hy
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with h | rfl | h
  · exact ⟨β, hβ, level_subset_of_mem hβ h x hxα, hyβ⟩
  · exact ⟨α, hα, hxα, hyβ⟩
  · exact ⟨α, hα, hxα, level_subset_of_mem hα h y hyβ⟩

/-- `L(B)` is closed under the operations. -/
lemma InL.of_isOp {B x y z : M} (hx : InL B x) (hy : InL B y) (h : IsOp z x y) : InL B z := by
  obtain ⟨α, hα, hxα, hyα⟩ := hx.common hy
  exact ⟨succ α, hα.succ, step_level_subset hα.succ (mem_succ_self α) z
    (mem_step_of_isOp (mem_succ_iff.2 (.inr hxα)) (mem_succ_iff.2 (.inr hyα)) h)⟩

lemma inL_doubleton {B x y : M} (hx : InL B x) (hy : InL B y) : InL B (doubleton x y) :=
  hx.of_isOp hy (by simp [IsOp])

lemma kpair_eq_doubleton (x y : M) :
    (⟨x, y⟩ₖ : M) = doubleton (doubleton x x) (doubleton x y) := by
  simp [kpair, ← pair_eq_doubleton]

/-! ### Transitivity -/

open TransitiveClosure in
/-- `{x}`, the members of `x`, their members, and so on. -/
noncomputable def tcl (x : M) : M := transClosure ({x} : M)

instance tcl.definable : ℒₛₑₜ-function₁[M] tcl := by unfold tcl; definability

/-- `x`, its members, their members and so on all belong to `L(B)`. -/
def HerInL (B x : M) : Prop := ∀ t ∈ tcl x, InL B t

instance HerInL.definable : ℒₛₑₜ-relation[M] HerInL := by unfold HerInL; definability

open TransitiveClosure in
lemma transClosure_subset {x y : M} (hxy : x ⊆ y) (hy : IsTransitive y) : transClosure x ⊆ y :=
  fun z hz => by
    obtain ⟨n, hn, hzn⟩ := mem_transClosure_iff.1 hz
    exact itersUnion_subset_of_isTransitive hxy hy hn z hzn

namespace HerInL

open TransitiveClosure

variable {B x y z : M}

lemma inL (h : HerInL B x) : InL B x := h x (self_subset_transClosure x (by simp))

lemma of_mem (h : HerInL B x) (hy : y ∈ x) : HerInL B y := fun t ht => by
  refine h t (transClosure_subset (fun z hz => ?_) isTransitive_transClosure t ht)
  obtain rfl := mem_singleton_iff.1 hz
  exact isTransitive_transClosure.transitive x (self_subset_transClosure x (by simp)) z hy

lemma of_forall_mem (hz : InL B z) (h : ∀ x ∈ z, HerInL B x) : HerInL B z := by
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

lemma doubleton (hx : HerInL B x) (hy : HerInL B y) : HerInL B (SetTheory.doubleton x y) :=
  of_forall_mem (inL_doubleton hx.inL hy.inL) fun w hw => by
    rcases mem_doubleton_iff.1 hw with rfl | rfl <;> assumption

lemma kpair (hx : HerInL B x) (hy : HerInL B y) : HerInL B ⟨x, y⟩ₖ := by
  rw [kpair_eq_doubleton]
  exact (hx.doubleton hx).doubleton (hx.doubleton hy)

lemma of_kpair (h : HerInL B ⟨x, y⟩ₖ) : HerInL B x ∧ HerInL B y := by
  have h' : HerInL B ({x, y} : M) := h.of_mem (by simp [SetTheory.kpair])
  exact ⟨h'.of_mem (by simp), h'.of_mem (by simp)⟩

lemma of_isOp (hx : HerInL B x) (hy : HerInL B y) (h : IsOp z x y) : HerInL B z := by
  refine of_forall_mem (hx.inL.of_isOp hy.inL h) fun w hw => ?_
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx.of_mem hw
  · rcases mem_doubleton_iff.1 hw with rfl | rfl <;> assumption
  · obtain ⟨u, hu, hwu⟩ := mem_sUnion_iff.1 hw
    exact (hx.of_mem hu).of_mem hwu
  · exact hx.of_mem (mem_sdiff_iff.1 hw).1
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.1 hw
    exact (hx.of_mem ha).kpair (hy.of_mem hb)
  · obtain ⟨b, hb⟩ := mem_domain_iff.1 hw
    exact (hx.of_mem hb).of_kpair.1
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sndOp_iff.1 hw
    exact ((hx.of_mem ha).kpair (hy.of_mem hb)).kpair (hy.of_mem hb)
  · obtain ⟨a, b, hb, c, hac, rfl⟩ := mem_liftOp_iff.1 hw
    exact ((hx.of_mem hac).of_kpair.1.kpair (hy.of_mem hb)).kpair (hx.of_mem hac).of_kpair.2
  · obtain ⟨b, c, hb, -, -⟩ := mem_memOp_iff.1 hw
    exact (hx.of_mem hb).of_kpair.1

/-- If `B` is transitive, every member of `L(B)` is hereditarily in `L(B)`. -/
lemma of_inL (hB : IsTransitive B) (hx : InL B x) : HerInL B x := by
  obtain ⟨α, hα, hxα⟩ := hx
  suffices h : ∀ α : Ordinal M, ∀ x ∈ level B α.val, HerInL B x from
    h (IsOrdinal.toOrdinal α) x hxα
  apply transfinite_induction (P := fun α => ∀ x ∈ level B α, HerInL B x)
  · definability
  · intro α ih x hx
    rcases (mem_level_iff α.ordinal).1 hx with hx | ⟨β, hβ, hx⟩
    · intro t ht
      exact InL.of_mem_base (transClosure_subset (by simpa using hx) hB t ht)
    · have hβo : IsOrdinal β := IsOrdinal.of_mem hβ
      have ihβ : ∀ y ∈ level B β, HerInL B y := ih (IsOrdinal.toOrdinal β) hβ
      have hsucc : ∀ y ∈ succ (level B β), HerInL B y := fun y hy => by
        rcases mem_succ_iff.1 hy with rfl | hy
        · exact of_forall_mem (inL_level hβo) ihβ
        · exact ihβ y hy
      obtain ⟨u, hu, v, hv, h⟩ := mem_step_iff.1 hx
      exact (hsucc u hu).of_isOp (hsucc v hv) h

end HerInL

/-- If `B` is transitive, then `L(B)` is a transitive class. -/
theorem InL.of_mem {B x y : M} (hB : IsTransitive B) (hx : InL B x) (hy : y ∈ x) : InL B y :=
  ((HerInL.of_inL hB hx).of_mem hy).inL

end

/-! ### Transitive classes as structures -/

/-- The elements of `M` belonging to `N`, with the membership relation of `M`. All notions defined
for arbitrary structures, such as `AD` and `DC`, can be applied to `Inner N`; their quantifiers then
range over the elements of `N` only. -/
@[ext] structure Inner (N : Set M) : Type u where
  /-- The element of `M`. -/
  val : M
  property : val ∈ N

instance (N : Set M) : setLang.Structure (Inner N) where
  funMap f _ := f.elim
  RelMap r v := FirstOrder.Language.Structure.RelMap r fun i => (v i).val

lemma Inner.rel_iff {N : Set M} {x y : Inner N} : x ε y ↔ x.val ε y.val := by
  unfold Mem
  change FirstOrder.Language.Structure.RelMap (L := setLang) (M := M) SetRel.mem _ ↔ _
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  match i with
  | 0 => rfl
  | 1 => rfl

omit [setLang.Structure M] in
lemma Inner.val_inj {N : Set M} {x y : Inner N} : x.val = y.val ↔ x = y :=
  ⟨Inner.ext, congrArg _⟩

lemma Inner.mem_iff {N : Set M} {x y : Inner N} : x ∈ y ↔ x.val ∈ y.val := Inner.rel_iff

/-! ### `L(D, ℝ)` -/

/-- `x` belongs to `L(D, ℝ)`, computed in `M`. Here `R` is the set of reals of `M`, and the bottom
level of the hierarchy is the transitive closure of `{D, R}`. The definition is meant for models of
ZF. -/
def InLReal (D R x : M) : Prop :=
  ∃ (_ : Nonempty M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙), InL (TransitiveClosure.transClosure ({D, R} : M)) x

/-- The inner model `L(D, ℝ)` of `M`, as a structure: its elements are the elements of `M` in the
class, and its membership relation is that of `M`. -/
abbrev LReal (D R : M) : Type u := Inner {x : M | InLReal D R x}

section

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma inLReal_iff {D R x : M} :
    InLReal D R x ↔ InL (TransitiveClosure.transClosure ({D, R} : M)) x :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨inferInstance, inferInstance, h⟩⟩

/-- `L(D, ℝ)` is a transitive class. -/
theorem InLReal.of_mem {D R x y : M} (hx : InLReal D R x) (hy : y ∈ x) : InLReal D R y :=
  inLReal_iff.2 ((inLReal_iff.1 hx).of_mem TransitiveClosure.isTransitive_transClosure hy)

theorem inLReal_left (D R : M) : InLReal D R D :=
  inLReal_iff.2 (.of_mem_base (TransitiveClosure.self_subset_transClosure D (by simp)))

theorem inLReal_right (D R : M) : InLReal D R R :=
  inLReal_iff.2 (.of_mem_base (TransitiveClosure.self_subset_transClosure R (by simp)))

end

end ADPlus
