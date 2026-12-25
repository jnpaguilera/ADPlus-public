import ADPlus.KDefInit

/-!
# Definability from parameters in a given class: the calculus

See `ADPlus.KDefInit` for an explanation.

**Attribution.** Parts of this file are adapted from the files `Tarski/Definability.lean`,
`Tarski/HierarchicalDefinability/Basic.lean` and `Arithmetic/Definability/BoundedDefinable.lean` in
the folder `Foundation/FirstOrder` of the Foundation library
(https://github.com/FormalizedFormalLogic/Foundation), which is licensed under the Apache License
2.0; see `LICENSES/Apache-2.0.txt`. They were changed: parameters are taken from a given class `K`
instead of the whole model.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] {K : Set M} {k l : ℕ}

/-- `P` is defined by a formula with parameters from `K`. -/
class KDef (K : Set M) {k : ℕ} (P : (Fin k → M) → Prop) : Prop where
  out : ∃ φ : SetTheorySemiformula K k, ∀ v, φ.Eval v (Subtype.val : K → M) ↔ P v

/-- `f` is defined by a formula with parameters from `K`. -/
abbrev KFun (K : Set M) {k : ℕ} (f : (Fin k → M) → M) : Prop :=
  KDef K (k := k + 1) fun v => v 0 = f (v ·.succ)

abbrev KDef₁ (K : Set M) (P : M → Prop) : Prop := KDef K (k := 1) fun v => P (v 0)
abbrev KDef₂ (K : Set M) (P : M → M → Prop) : Prop := KDef K (k := 2) fun v => P (v 0) (v 1)
abbrev KDef₃ (K : Set M) (P : M → M → M → Prop) : Prop :=
  KDef K (k := 3) fun v => P (v 0) (v 1) (v 2)
abbrev KDef₄ (K : Set M) (P : M → M → M → M → Prop) : Prop :=
  KDef K (k := 4) fun v => P (v 0) (v 1) (v 2) (v 3)
abbrev KDef₅ (K : Set M) (P : M → M → M → M → M → Prop) : Prop :=
  KDef K (k := 5) fun v => P (v 0) (v 1) (v 2) (v 3) (v 4)
abbrev KFun₁ (K : Set M) (f : M → M) : Prop := KFun K (k := 1) fun v => f (v 0)
abbrev KFun₂ (K : Set M) (f : M → M → M) : Prop := KFun K (k := 2) fun v => f (v 0) (v 1)
abbrev KFun₃ (K : Set M) (f : M → M → M → M) : Prop :=
  KFun K (k := 3) fun v => f (v 0) (v 1) (v 2)
abbrev KFun₄ (K : Set M) (f : M → M → M → M → M) : Prop :=
  KFun K (k := 4) fun v => f (v 0) (v 1) (v 2) (v 3)

namespace KDef

variable {P Q R : (Fin k → M) → Prop}

lemma of_iff (H : KDef K Q) (h : ∀ x, P x ↔ Q x) : KDef K P := by
  rwa [show P = Q from funext fun v => propext (h v)]

/-- A relation given by an explicit formula is definable without parameters. -/
lemma of_defined {φ : SetTheorySemisentence k} (h : Defined P φ) : KDef K P :=
  ⟨Rewriting.emb φ, fun v => by simp [Semiformula.eval_emb]⟩

lemma mono {K' : Set M} (H : KDef K P) (h : K ⊆ K') : KDef K' P := by
  obtain ⟨φ, hφ⟩ := H
  refine ⟨Rew.rewriteMap (Set.inclusion h) ▹ φ, fun v => ?_⟩
  rw [← hφ]
  simp [Semiformula.eval_rewriteMap]

lemma const (p : Prop) : KDef K fun _ : Fin k → M => p := by
  by_cases hp : p
  · exact ⟨⊤, by intro _; simp [hp]⟩
  · exact ⟨⊥, by intro _; simp [hp]⟩

lemma and (hP : KDef K P) (hQ : KDef K Q) : KDef K fun v => P v ∧ Q v := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⋏ ψ, fun v => by simp [hφ, hψ]⟩

lemma or (hP : KDef K P) (hQ : KDef K Q) : KDef K fun v => P v ∨ Q v := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⋎ ψ, fun v => by simp [hφ, hψ]⟩

lemma imp (hP : KDef K P) (hQ : KDef K Q) : KDef K fun v => P v → Q v := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ 🡒 ψ, fun v => by simp [hφ, hψ]⟩

lemma not (hP : KDef K P) : KDef K fun v => ¬ P v := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨∼φ, fun v => by simp [hφ]⟩

lemma iff (hP : KDef K P) (hQ : KDef K Q) : KDef K fun v => (P v ↔ Q v) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ 🡘 ψ, fun v => by simp [hφ, hψ]⟩

lemma all {R : (Fin k → M) → M → Prop} (hR : KDef K fun w : Fin (k + 1) → M => R (w ·.succ) (w 0)) :
    KDef K fun v => ∀ x, R v x := by
  obtain ⟨φ, hφ⟩ := hR
  exact ⟨∀¹ φ, fun v => by simp [hφ]⟩

lemma exs {R : (Fin k → M) → M → Prop} (hR : KDef K fun w : Fin (k + 1) → M => R (w ·.succ) (w 0)) :
    KDef K fun v => ∃ x, R v x := by
  obtain ⟨φ, hφ⟩ := hR
  exact ⟨∃¹ φ, fun v => by simp [hφ]⟩

instance eq : KDef₂ K (Eq : M → M → Prop) := ⟨“x y. x = y”, fun _ => by simp⟩

instance mem : KDef₂ K (Membership.mem : M → M → Prop) := ⟨“x y. y ∈ x”, fun _ => by simp⟩

lemma fintype_all {n : ℕ} {P : Fin n → (Fin k → M) → Prop} (h : ∀ i, KDef K (P i)) :
    KDef K fun v => ∀ i, P i v := by
  induction n with
  | zero => exact (const True).of_iff fun v => by simp
  | succ n ih =>
    exact ((h 0).and (ih fun i => h i.succ)).of_iff fun v => Fin.forall_fin_succ

lemma retraction (h : KDef K P) {n : ℕ} (f : Fin k → Fin n) :
    KDef K fun v => P fun i => v (f i) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨(Rew.subst fun i => #(f i)) ▹ φ, fun v => by simp [← hφ, Function.comp_def]⟩

lemma exsVec {k l : ℕ} {P : (Fin k → M) → (Fin l → M) → Prop}
    (h : KDef K fun w : Fin (k + l) → M => P (fun i => w (i.castAdd l)) fun j => w (j.natAdd k)) :
    KDef K fun v : Fin k → M => ∃ ys : Fin l → M, P v ys := by
  induction l generalizing k with
  | zero => simpa [Matrix.empty_eq] using h
  | succ l ih =>
    suffices KDef K fun v : Fin k → M => ∃ y, ∃ ys : Fin l → M, P v (y :> ys) by
      refine this.of_iff fun x => ⟨?_, ?_⟩
      · rintro ⟨ys, h⟩; exact ⟨ys 0, (ys ·.succ), by simpa using h⟩
      · rintro ⟨y, ys, h⟩; exact ⟨_, h⟩
    apply exs; apply ih
    let g : Fin (k + (l + 1)) → Fin (k + 1 + l) :=
      Matrix.vecAppend rfl (fun x => x.succ.castAdd l)
        (Fin.castAdd l 0 :> fun j => j.natAdd (k + 1))
    refine (retraction h g).of_iff fun v => ?_
    simp only [g]
    apply iff_of_eq; congr
    · ext i; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
    · ext i
      cases i using Fin.cases with
      | zero => simp only [Matrix.cons_val_zero]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
      | succ i => simp only [Matrix.cons_val_succ]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]

lemma substitution {P : (Fin k → M) → Prop} {f : Fin k → (Fin l → M) → M} (hP : KDef K P)
    (hf : ∀ i, KFun K (f i)) : KDef K fun z => P (f · z) := by
  have : KDef K fun z => ∃ ys : Fin k → M, (∀ i, ys i = f i z) ∧ P ys := by
    apply exsVec; apply and
    · apply fintype_all; intro i
      simpa using retraction (hf i) (i.natAdd l :> fun i => i.castAdd k)
    · exact retraction hP (Fin.natAdd l)
  refine this.of_iff fun v => ⟨fun hP => ⟨(f · v), by simp, hP⟩, ?_⟩
  rintro ⟨ys, hys, hP⟩
  obtain rfl : ys = fun i => f i v := funext hys
  exact hP

end KDef

lemma KDef₁.comp {P : M → Prop} {f : (Fin k → M) → M} [hP : KDef₁ K P] (hf : KFun K f) :
    KDef K fun v => P (f v) :=
  KDef.substitution (f := ![f]) hP (by simpa using hf)

lemma KDef₂.comp {P : M → M → Prop} {f g : (Fin k → M) → M} [hP : KDef₂ K P] (hf : KFun K f)
    (hg : KFun K g) : KDef K fun v => P (f v) (g v) :=
  KDef.substitution (f := ![f, g]) hP (by simp [Fin.forall_fin_succ, hf, hg])

lemma KDef₃.comp {P : M → M → M → Prop} {f₁ f₂ f₃ : (Fin k → M) → M} [hP : KDef₃ K P]
    (h₁ : KFun K f₁) (h₂ : KFun K f₂) (h₃ : KFun K f₃) : KDef K fun v => P (f₁ v) (f₂ v) (f₃ v) :=
  KDef.substitution (f := ![f₁, f₂, f₃]) hP (by simp [Fin.forall_fin_succ, h₁, h₂, h₃])

lemma KDef₄.comp {P : M → M → M → M → Prop} {f₁ f₂ f₃ f₄ : (Fin k → M) → M} [hP : KDef₄ K P]
    (h₁ : KFun K f₁) (h₂ : KFun K f₂) (h₃ : KFun K f₃) (h₄ : KFun K f₄) :
    KDef K fun v => P (f₁ v) (f₂ v) (f₃ v) (f₄ v) :=
  KDef.substitution (f := ![f₁, f₂, f₃, f₄]) hP (by simp [Fin.forall_fin_succ, h₁, h₂, h₃, h₄])

lemma KDef₅.comp {P : M → M → M → M → M → Prop} {f₁ f₂ f₃ f₄ f₅ : (Fin k → M) → M}
    [hP : KDef₅ K P] (h₁ : KFun K f₁) (h₂ : KFun K f₂) (h₃ : KFun K f₃) (h₄ : KFun K f₄)
    (h₅ : KFun K f₅) : KDef K fun v => P (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) :=
  KDef.substitution (f := ![f₁, f₂, f₃, f₄, f₅]) hP
    (by simp [Fin.forall_fin_succ, h₁, h₂, h₃, h₄, h₅])

/-- The element `c` is definable from parameters in `K`. -/
class KElem (K : Set M) (c : M) : Prop where
  out : KDef₁ K fun x => x = c

lemma KElem.of_mem {c : M} (hc : c ∈ K) : KElem K c :=
  ⟨⟨“x. x = &(⟨c, hc⟩ : K)”, fun _ => by simp⟩⟩

namespace KFun

lemma projection (i : Fin k) : KFun K fun w : Fin k → M => w i :=
  ⟨“x. x = #i.succ”, fun _ => by simp⟩

lemma const {c : M} (h : KElem K c) : KFun K fun _ : Fin k → M => c :=
  (KDef.retraction (n := k + 1) h.out ![0]).of_iff fun v => by simp

lemma substitution {F : (Fin k → M) → M} {f : Fin k → (Fin l → M) → M} (hF : KFun K F)
    (hf : ∀ i, KFun K (f i)) : KFun K fun z => F fun i => f i z := by
  simpa using KDef.substitution (f := (· 0) :> fun i w => f i (w ·.succ)) hF <| by
    intro i
    cases i using Fin.cases with
    | zero => simpa using projection _
    | succ i => simpa using KDef.retraction (hf i) (0 :> (·.succ.succ))

end KFun

lemma KFun₁.comp {F : M → M} {f : (Fin k → M) → M} [hF : KFun₁ K F] (hf : KFun K f) :
    KFun K fun v => F (f v) :=
  KFun.substitution (f := ![f]) hF (by simp [hf])

lemma KFun₂.comp {F : M → M → M} {f₁ f₂ : (Fin k → M) → M} [hF : KFun₂ K F] (h₁ : KFun K f₁)
    (h₂ : KFun K f₂) : KFun K fun v => F (f₁ v) (f₂ v) :=
  KFun.substitution (f := ![f₁, f₂]) hF (by simp [Fin.forall_fin_succ, *])

lemma KFun₃.comp {F : M → M → M → M} {f₁ f₂ f₃ : (Fin k → M) → M} [hF : KFun₃ K F]
    (h₁ : KFun K f₁) (h₂ : KFun K f₂) (h₃ : KFun K f₃) : KFun K fun v => F (f₁ v) (f₂ v) (f₃ v) :=
  KFun.substitution (f := ![f₁, f₂, f₃]) hF (by simp [Fin.forall_fin_succ, *])

lemma KFun₄.comp {F : M → M → M → M → M} {f₁ f₂ f₃ f₄ : (Fin k → M) → M} [hF : KFun₄ K F]
    (h₁ : KFun K f₁) (h₂ : KFun K f₂) (h₃ : KFun K f₃) (h₄ : KFun K f₄) :
    KFun K fun v => F (f₁ v) (f₂ v) (f₃ v) (f₄ v) :=
  KFun.substitution (f := ![f₁, f₂, f₃, f₄]) hF (by simp [Fin.forall_fin_succ, *])

/-- A function definable from parameters in `K` takes such parameters to elements definable from
parameters in `K`. -/
lemma KElem.fun₁ {F : M → M} [hF : KFun₁ K F] {a : M} (ha : KElem K a) : KElem K (F a) :=
  ⟨((KFun₁.comp (F := F) (k := 1) (KFun.const ha)).retraction (n := 1)
      (0 :> fun i => i)).of_iff fun v => by
    simp⟩

lemma KElem.fun₂ {F : M → M → M} [hF : KFun₂ K F] {a b : M} (ha : KElem K a) (hb : KElem K b) :
    KElem K (F a b) :=
  ⟨((KFun₂.comp (F := F) (k := 1) (KFun.const ha) (KFun.const hb)).retraction (n := 1)
    (0 :> fun i => i)).of_iff fun v => by simp⟩

lemma KElem.fun₃ {F : M → M → M → M} [hF : KFun₃ K F] {a b c : M} (ha : KElem K a)
    (hb : KElem K b) (hc : KElem K c) : KElem K (F a b c) :=
  ⟨((KFun₃.comp (F := F) (k := 1) (KFun.const ha) (KFun.const hb) (KFun.const hc)).retraction (n :=
      1)
    (0 :> fun i => i)).of_iff fun v => by simp⟩

attribute [aesop 5 (rule_sets := [KDefinability]) safe] KElem.fun₁ KElem.fun₂ KElem.fun₃

attribute [aesop (rule_sets := [KDefinability]) norm] Function.comp_def

attribute [aesop 4 (rule_sets := [KDefinability]) safe] KFun.projection KFun.const KDef.const

attribute [aesop (rule_sets := [KDefinability]) safe forward] KElem.of_mem

attribute [aesop 5 (rule_sets := [KDefinability]) safe] KFun₁.comp KFun₂.comp KFun₃.comp KFun₄.comp

attribute [aesop 6 (rule_sets := [KDefinability]) safe] KDef₁.comp KDef₂.comp KDef₃.comp KDef₄.comp
  KDef₅.comp

attribute [aesop 10 (rule_sets := [KDefinability]) safe] KDef.not KDef.imp KDef.iff

attribute [aesop 11 (rule_sets := [KDefinability]) safe] KDef.and KDef.or KDef.all KDef.exs

macro "kdefinability" : tactic =>
  `(tactic| aesop (config := { terminal := true })
    (rule_sets := [$(Lean.mkIdent `KDefinability):ident]))

example (c : M) (hc : c ∈ K) : KDef₂ K fun x y => ∀ z, z ∈ x → (z = c ∨ y ∈ z) := by kdefinability

end ADPlus
