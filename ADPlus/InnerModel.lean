import ADPlus.Constructible

/-!
# `L(D, ℝ)` is a model of ZF

An *inner class* of a model `M` of ZF (`IsInnerClass`) is a transitive class, definable with
parameters, that is closed under the nine operations of `ADPlus.Constructible`, has an inductive
set as a member, and satisfies a collection property. We prove a version of Jech, *Set Theory*,
Theorem 13.9: every inner class satisfies ZF (`IsInnerClass.models_ZF`). It follows that `L(D, ℝ)`
satisfies ZF (`LReal.models_ZF`), and that it contains all ordinals (`inLReal_ordinal`).

The main step is `IsInnerClass.exists_truthSet`: for every formula `φ` and every set `A` in the
class `N`, the set of finite sequences of elements of `A` for which `φ` is true in `N` belongs to
`N`. It is proved by induction on `φ` in Lean. Only actual formulas are needed, because the axiom
schemas of ZF consist of these; no coding of formulas inside `M` is involved.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

/-! ### Relativized truth -/

section relTrue

open FirstOrder.Language (BoundedFormula)

variable {α : Type}

/-- Truth of a formula in the class `N`: quantifiers range over the elements of `N`. The parameters
`p` and the variables `v` are elements of `M`. -/
def RelTrue (N : Set M) (p : α → M) : {k : ℕ} → setLang.BoundedFormula α k → (Fin k → M) → Prop
  | _, .falsum, _ => False
  | _, .equal t s, v => t.realize (Sum.elim p v) = s.realize (Sum.elim p v)
  | _, .rel R ts, v => FirstOrder.Language.Structure.RelMap R fun i => (ts i).realize (Sum.elim p v)
  | _, .imp φ ψ, v => RelTrue N p φ v → RelTrue N p ψ v
  | _, .all φ, v => ∀ x ∈ N, RelTrue N p φ (Fin.snoc v x)

lemma realize_val {N : Set M} {k : ℕ} (p : α → Inner N) (v : Fin k → Inner N)
    (t : setLang.Term (α ⊕ Fin k)) :
    t.realize (Sum.elim (fun a => (p a).val) fun i => (v i).val) =
      (t.realize (Sum.elim p v)).val := by
  cases t with
  | var a => rcases a with a | i <;> simp
  | func f _ => exact f.elim

/-- Relativized truth is truth in the structure `Inner N`. -/
theorem relTrue_iff {N : Set M} {k : ℕ} (φ : setLang.BoundedFormula α k) (p : α → Inner N)
    (v : Fin k → Inner N) :
    RelTrue N (fun a => (p a).val) φ (fun i => (v i).val) ↔ φ.Realize p v := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [RelTrue, realize_val, BoundedFormula.Realize]
    exact Inner.val_inj
  | rel R ts =>
    simp only [RelTrue, realize_val, BoundedFormula.Realize]
    exact Iff.rfl
  | imp φ ψ h₁ h₂ => simp only [RelTrue, BoundedFormula.Realize, h₁, h₂]
  | all φ h =>
    simp only [RelTrue, BoundedFormula.Realize]
    constructor
    · intro H x
      rw [← h]
      convert H x.val x.property using 1
      exact (Fin.comp_snoc Inner.val v x)
    · intro H x hx
      have := (h (Fin.snoc v ⟨x, hx⟩)).2 (H ⟨x, hx⟩)
      convert this using 1
      exact (Fin.comp_snoc Inner.val v (⟨x, hx⟩ : Inner N)).symm

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma realize_definable {k : ℕ} (p : α → M) (t : setLang.Term (α ⊕ Fin k)) :
    (ℒₛₑₜ).DefinableFunction (fun v : Fin k → M => t.realize (Sum.elim p v)) := by
  cases t with
  | var a =>
    rcases a with a | i
    · simpa using Language.DefinableFunction.const (p a)
    · simpa using Language.DefinableFunction.projection i
  | func f _ => exact f.elim

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma relTrue_mem_iff {N : Set M} {k : ℕ} (p : α → M) (ts : Fin 2 → setLang.Term (α ⊕ Fin k))
    (v : Fin k → M) :
    RelTrue N p (.rel (SetRel.mem : setLang.Relations 2) ts) v ↔
      (ts 0).realize (Sum.elim p v) ∈ (ts 1).realize (Sum.elim p v) :=
  iff_of_eq (congrArg (FirstOrder.Language.Structure.RelMap (L := setLang) (M := M) SetRel.mem)
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- If `N` is definable in `M`, then so is truth in `N`, for each formula. -/
theorem relTrue_definable {N : Set M} (hN : ℒₛₑₜ-predicate (fun x => x ∈ N)) {k : ℕ}
    (φ : setLang.BoundedFormula α k) (p : α → M) : (ℒₛₑₜ).Definable (RelTrue N p φ) := by
  induction φ with
  | falsum => exact Language.Definable.const False
  | equal t s =>
    exact Language.DefinableRel.comp (P := Eq) (realize_definable p t) (realize_definable p s)
  | rel R ts =>
    cases R with
    | mem =>
      refine (Language.DefinableRel.comp (P := (Membership.mem : M → M → Prop))
        (realize_definable p (ts 1)) (realize_definable p (ts 0))).of_iff fun v =>
        relTrue_mem_iff p ts v
  | imp φ ψ h₁ h₂ => exact h₁.imp h₂
  | @all k φ h =>
    refine Language.Definable.all (R := fun v x => x ∈ N → RelTrue N p φ (Fin.snoc v x)) ?_
    refine Language.Definable.imp ?_ ?_
    · exact Language.DefinablePred.comp (P := fun x => x ∈ N)
        (Language.DefinableFunction.projection 0)
    · refine (h.retraction (Fin.snoc (fun i => i.succ) 0 : Fin (k + 1) → Fin (k + 1))).of_iff
        fun w => iff_of_eq (congrArg _ ?_)
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end relTrue

/-! ### Finite sequences of variables -/

section env

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The code `⟨…⟨⟨∅, v₀⟩, v₁⟩, …⟩` of a finite sequence. -/
noncomputable def env : {k : ℕ} → (Fin k → M) → M
  | 0, _ => ∅
  | _ + 1, v => ⟨env fun i => v i.castSucc, v (Fin.last _)⟩ₖ

/-- The set of codes of sequences of length `k` of elements of `A`. -/
noncomputable def pw (A : M) : ℕ → M
  | 0 => {∅}
  | k + 1 => pw A k ×ˢ A

/-- The sequence coded by `e`. -/
noncomputable def dec : (k : ℕ) → M → Fin k → M
  | 0, _ => Fin.elim0
  | k + 1, e => Fin.snoc (dec k (kpair.π₁ e)) (kpair.π₂ e)

@[simp] lemma env_snoc {k : ℕ} (v : Fin k → M) (x : M) :
    env (Fin.snoc v x : Fin (k + 1) → M) = ⟨env v, x⟩ₖ := by simp [env]

@[simp] lemma dec_env {k : ℕ} (v : Fin k → M) : dec k (env v) = v := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    simp only [env, dec, kpair.π₁_kpair, kpair.π₂_kpair, ih]
    exact Fin.snoc_init_self v

lemma env_mem_pw_iff {k : ℕ} {A : M} {v : Fin k → M} : env v ∈ pw A k ↔ ∀ i, v i ∈ A := by
  induction k with
  | zero => simp [env, pw]
  | succ k ih => simp [env, pw, ih, Fin.forall_fin_succ']

lemma exists_of_mem_pw {k : ℕ} {A e : M} (h : e ∈ pw A k) : ∃ v : Fin k → M, e = env v := by
  induction k generalizing e with
  | zero => exact ⟨Fin.elim0, by simpa [pw, env] using h⟩
  | succ k ih =>
    obtain ⟨e', he', x, -, rfl⟩ := mem_prod_iff.1 h
    obtain ⟨v, rfl⟩ := ih he'
    exact ⟨Fin.snoc v x, by simp⟩

lemma dec_definable (k : ℕ) (i : Fin k) : ℒₛₑₜ-function₁ (fun e : M => dec k e i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [dec] using kpair.π₂.definable (V := M)
    · have := ih i
      have h : (ℒₛₑₜ).DefinableFunction (fun v : Fin 1 → M => dec k (kpair.π₁ (v 0)) i) :=
        Language.DefinableFunction₁.comp (F := fun e : M => dec k e i)
          (Language.DefinableFunction₁.comp (F := (kpair.π₁ : M → M))
            (Language.DefinableFunction.projection 0))
      simpa [dec] using h

end env

/-! ### Inner classes -/

section inner

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma exists_mem_definable {N : Set M} {Ψ : M → M → Prop} (hN : ℒₛₑₜ-predicate (fun x => x ∈ N))
    (hΨ : ℒₛₑₜ-relation Ψ) : ℒₛₑₜ-predicate (fun e => ∃ x, x ∈ N ∧ Ψ e x) := by definability

/-- `N` is a transitive class of `M`, definable with parameters, closed under the nine operations
and having an inductive set as a member; and whenever each `e` in a set `P` of `M` has some `x ∈ N`
with `Ψ e x`, there is a set `Y ∈ N` containing such an `x` for each `e`. -/
structure IsInnerClass (N : Set M) : Prop where
  definable : ℒₛₑₜ-predicate (fun x => x ∈ N)
  trans : ∀ {x y : M}, x ∈ N → y ∈ x → y ∈ N
  op : ∀ {x y z : M}, x ∈ N → y ∈ N → IsOp z x y → z ∈ N
  inf : ∃ w ∈ N, SetTheory.IsInductive w
  coll : ∀ (P : M) (Ψ : M → M → Prop), (ℒₛₑₜ-relation Ψ) → (∀ e ∈ P, ∃ x ∈ N, Ψ e x) →
    ∃ Y ∈ N, ∀ e ∈ P, ∃ x ∈ Y, Ψ e x

namespace IsInnerClass

variable {N : Set M} (hN : IsInnerClass N)

include hN

lemma doubleton_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : doubleton x y ∈ N :=
  hN.op hx hy (by simp [IsOp])
lemma sUnion_mem {x : M} (hx : x ∈ N) : ⋃ˢ x ∈ N := hN.op hx hx (by simp [IsOp])
lemma sdiff_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : x \ y ∈ N := hN.op hx hy (by simp [IsOp])
lemma prod_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : x ×ˢ y ∈ N := hN.op hx hy (by simp [IsOp])
lemma domain_mem {x : M} (hx : x ∈ N) : domain x ∈ N := hN.op hx hx (by simp [IsOp])
lemma sndOp_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : sndOp x y ∈ N := hN.op hx hy (by simp [IsOp])
lemma liftOp_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : liftOp x y ∈ N :=
  hN.op hx hy (by simp [IsOp])
lemma memOp_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : memOp x y ∈ N := hN.op hx hy (by simp [IsOp])

lemma union_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : x ∪ y ∈ N :=
  hN.sUnion_mem (hN.doubleton_mem hx hy)

lemma inter_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : x ∩ y ∈ N := by
  have : x ∩ y = x \ (x \ y) := by ext z; simp +contextual
  exact this ▸ hN.sdiff_mem hx (hN.sdiff_mem hx hy)

lemma singleton_mem {x : M} (hx : x ∈ N) : ({x} : M) ∈ N := hN.doubleton_mem hx hx

lemma empty_mem : (∅ : M) ∈ N := by
  obtain ⟨w, hw, h, -⟩ := hN.inf
  exact hN.trans hw h

lemma kpair_mem {x y : M} (hx : x ∈ N) (hy : y ∈ N) : (⟨x, y⟩ₖ : M) ∈ N := by
  rw [kpair_eq_doubleton]
  exact hN.doubleton_mem (hN.doubleton_mem hx hx) (hN.doubleton_mem hx hy)

lemma pw_mem {A : M} (hA : A ∈ N) (k : ℕ) : pw A k ∈ N := by
  induction k with
  | zero => exact hN.singleton_mem hN.empty_mem
  | succ k ih => exact hN.prod_mem ih hA

/-- The graph of a term, as a function of the variables, restricted to a set. -/
lemma exists_term {α : Type} (p : α → M) (hp : ∀ a, p a ∈ N) {A : M} (hA : A ∈ N) {k : ℕ}
    (t : setLang.Term (α ⊕ Fin k)) :
    ∃ T ∈ N, ∀ v : Fin k → M, (∀ i, v i ∈ A) →
      ∀ y, ⟨env v, y⟩ₖ ∈ T ↔ y = t.realize (Sum.elim p v) := by
  cases t with
  | func f _ => exact f.elim
  | var a =>
    rcases a with a | i
    · refine ⟨pw A k ×ˢ ({p a} : M), hN.prod_mem (hN.pw_mem hA k) (hN.singleton_mem (hp a)),
        fun v hv y => ?_⟩
      simp [env_mem_pw_iff.2 hv]
    · induction k with
      | zero => exact i.elim0
      | succ k ih =>
        refine Fin.lastCases ?_ (fun i => ?_) i
        · refine ⟨sndOp (pw A k) A, hN.sndOp_mem (hN.pw_mem hA k) hA, fun v hv y => ?_⟩
          simp only [mem_sndOp_iff, env, kpair_iff, FirstOrder.Language.Term.realize_var,
            Sum.elim_inr]
          constructor
          · rintro ⟨a, -, b, -, ⟨-, hb⟩, rfl⟩; exact hb.symm
          · rintro rfl
            exact ⟨_, env_mem_pw_iff.2 fun i => hv i.castSucc, _, hv (Fin.last k), ⟨rfl, rfl⟩, rfl⟩
        · obtain ⟨T, hT, h⟩ := ih i
          refine ⟨liftOp T A, hN.liftOp_mem hT hA, fun v hv y => ?_⟩
          simp only [mem_liftOp_iff, env, kpair_iff, FirstOrder.Language.Term.realize_var,
            Sum.elim_inr]
          have h' := h (fun i => v i.castSucc) (fun i => hv i.castSucc) y
          simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr] at h'
          rw [← h']
          constructor
          · rintro ⟨a, b, -, c, hac, ⟨rfl, -⟩, rfl⟩; exact hac
          · intro hy
            exact ⟨_, _, hv (Fin.last k), y, hy, ⟨rfl, rfl⟩, rfl⟩

/-- **The sets defined by formulas over `N` belong to `N`.** For every formula and every `A ∈ N`,
some set in `N` contains the code of a sequence `v` of elements of `A` exactly when the formula is
true of `v` in `N`. -/
theorem exists_truthSet {α : Type} (p : α → M) (hp : ∀ a, p a ∈ N) {k : ℕ}
    (φ : setLang.BoundedFormula α k) {A : M} (hA : A ∈ N) :
    ∃ S ∈ N, ∀ v : Fin k → M, (∀ i, v i ∈ A) → (env v ∈ S ↔ RelTrue N p φ v) := by
  induction φ generalizing A with
  | falsum => exact ⟨∅, hN.empty_mem, fun v _ => by simp [RelTrue]⟩
  | equal t s =>
    obtain ⟨T, hT, hT'⟩ := hN.exists_term p hp hA t
    obtain ⟨S, hS, hS'⟩ := hN.exists_term p hp hA s
    refine ⟨_, hN.domain_mem (hN.inter_mem hT hS), fun v hv => ?_⟩
    simp [mem_domain_iff, hT' v hv, hS' v hv, RelTrue]
  | rel R ts =>
    cases R with
    | mem =>
      obtain ⟨T, hT, hT'⟩ := hN.exists_term p hp hA (ts 0)
      obtain ⟨S, hS, hS'⟩ := hN.exists_term p hp hA (ts 1)
      refine ⟨_, hN.memOp_mem hT hS, fun v hv => ?_⟩
      rw [relTrue_mem_iff]
      simp [mem_memOp_iff, hT' v hv, hS' v hv]
  | @imp k φ ψ h₁ h₂ =>
    obtain ⟨S₁, hS₁, h₁⟩ := h₁ hA
    obtain ⟨S₂, hS₂, h₂⟩ := h₂ hA
    refine ⟨_, hN.sdiff_mem (hN.pw_mem hA k) (hN.sdiff_mem hS₁ hS₂), fun v hv => ?_⟩
    simp [env_mem_pw_iff.2 hv, h₁ v hv, h₂ v hv, RelTrue]
  | @all k φ h =>
    -- a set `Y ∈ N` containing a counterexample for each sequence that has one
    let Ψ : M → M → Prop := fun e x => ¬ RelTrue N p φ (Fin.snoc (dec k e) x)
    have hΨ : ℒₛₑₜ-relation Ψ := by
      refine Language.Definable.not ?_
      refine Language.Definable.substitution
        (f := (Fin.snoc (fun i v => dec k (v 0) i) (fun v => v 1) :
          Fin (k + 1) → (Fin 2 → M) → M)) (relTrue_definable hN.definable φ p) (fun i => ?_)
        |>.of_iff fun v => iff_of_eq (congrArg _ (funext fun i => ?_))
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := M) (k := 2) 1
        · have := dec_definable (M := M) k i
          simpa using Language.DefinableFunction₁.comp (F := fun e : M => dec k e i)
            (Language.DefinableFunction.projection (k := 2) 0)
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    obtain ⟨P, hP⟩ := separation_exists (pw A k) (fun e => ∃ x, x ∈ N ∧ Ψ e x)
      (exists_mem_definable hN.definable hΨ)
    obtain ⟨Y, hY, hYΨ⟩ := hN.coll P Ψ hΨ fun e he => ((hP e).1 he).2
    obtain ⟨S, hS, hS'⟩ := h (hN.union_mem hA hY)
    refine ⟨_, hN.sdiff_mem (hN.pw_mem hA k) (hN.domain_mem
      (hN.sdiff_mem (hN.prod_mem (hN.pw_mem hA k) hY) hS)),
      fun v hv => ?_⟩
    have hvS : ∀ x ∈ Y, (⟨env v, x⟩ₖ ∈ S ↔ RelTrue N p φ (Fin.snoc v x)) := fun x hx => by
      rw [← env_snoc]
      exact hS' _ (Fin.forall_fin_succ'.2 ⟨fun i => by simp [hv i], by simp [hx]⟩)
    have hvp := env_mem_pw_iff.2 hv
    simp only [mem_sdiff_iff, hvp, true_and, mem_domain_iff, kpair_mem_iff, not_exists, not_and,
      not_not, RelTrue]
    constructor
    · intro H x hx
      by_contra hcon
      obtain ⟨y, hy, hyΨ⟩ := hYΨ (env v) ((hP _).2 ⟨hvp, x, hx, by simpa [Ψ] using hcon⟩)
      exact hyΨ (by simpa using (hvS y hy).1 (H y hy))
    · intro H x hx
      exact (hvS x hx).2 (H x (hN.trans hY hx))

/-- Reading off a set from a set of codes of one-element sequences. -/
lemma exists_section {T Y : M} (hT : T ∈ N) (hY : Y ∈ N) :
    ∃ b ∈ N, ∀ y, y ∈ b ↔ y ∈ Y ∧ ⟨∅, y⟩ₖ ∈ T := by
  -- `⋃ ⋃ U` consists of the desired elements, and possibly `∅`
  let U : M := T ∩ (({∅} : M) ×ˢ Y)
  have hU : U ∈ N := hN.inter_mem hT (hN.prod_mem (hN.singleton_mem hN.empty_mem) hY)
  have hUU : ∀ y, y ∈ ⋃ˢ ⋃ˢ U ↔ (∃ z, ⟨∅, z⟩ₖ ∈ U ∧ y = ∅) ∨ ⟨∅, y⟩ₖ ∈ U := by
    intro y
    simp only [mem_sUnion_iff]
    constructor
    · rintro ⟨a, ⟨q, hq, haq⟩, hya⟩
      obtain ⟨e, he, z, hz, rfl⟩ := mem_prod_iff.1 (mem_inter_iff.1 hq).2
      obtain rfl := mem_singleton_iff.1 he
      rcases (by simpa [kpair] using haq : a = {∅} ∨ a = {∅, z}) with rfl | rfl
      · exact .inl ⟨z, hq, by simpa using hya⟩
      · rcases (by simpa using hya : y = ∅ ∨ y = z) with rfl | rfl
        · exact .inl ⟨z, hq, rfl⟩
        · exact .inr hq
    · rintro (⟨z, hz, rfl⟩ | hy)
      · exact ⟨{∅}, ⟨_, hz, by simp [kpair]⟩, by simp⟩
      · exact ⟨{∅, y}, ⟨_, hy, by simp [kpair]⟩, by simp⟩
  have hmem : ∀ y, ⟨∅, y⟩ₖ ∈ U ↔ y ∈ Y ∧ ⟨∅, y⟩ₖ ∈ T := fun y => by simp [U, and_comm]
  by_cases h0 : (⟨∅, ∅⟩ₖ : M) ∈ U
  · refine ⟨_, hN.sUnion_mem (hN.sUnion_mem hU), fun y => ?_⟩
    rw [hUU, ← hmem]
    constructor
    · rintro (⟨-, -, rfl⟩ | h); exacts [h0, h]
    · exact .inr
  · refine ⟨_, hN.sdiff_mem (hN.sUnion_mem (hN.sUnion_mem hU)) (hN.singleton_mem hN.empty_mem),
      fun y => ?_⟩
    rw [mem_sdiff_iff, hUU, ← hmem, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, -, rfl⟩ | h, hy⟩; exacts [absurd rfl hy, h]
    · intro h
      exact ⟨.inr h, by rintro rfl; exact h0 h⟩

/-- Separation, for truth in `N`. -/
lemma exists_sep {α : Type} (p : α → M) (hp : ∀ a, p a ∈ N) (φ : setLang.BoundedFormula α 1) {a : M}
    (ha : a ∈ N) : ∃ b ∈ N, ∀ x, x ∈ b ↔ x ∈ a ∧ RelTrue N p φ ![x] := by
  obtain ⟨S, hS, h⟩ := hN.exists_truthSet p hp φ ha
  obtain ⟨b, hb, hbS⟩ := hN.exists_section hS ha
  refine ⟨b, hb, fun x => (hbS x).trans (and_congr_right fun hx => ?_)⟩
  have := h ![x] (by simpa using hx)
  simpa [env] using this

/-- Every subset of the class `N` that belongs to `M` is contained in a member of `N`. -/
lemma almost_universal {X : M} (hX : ∀ x ∈ X, x ∈ N) : ∃ Y ∈ N, X ⊆ Y := by
  obtain ⟨Y, hY, h⟩ := hN.coll X (fun e x => x = e) (by definability)
    fun e he => ⟨e, hX e he, rfl⟩
  exact ⟨Y, hY, fun x hx => by obtain ⟨y, hy, rfl⟩ := h x hx; exact hy⟩

/-- Replacement, for truth in `N`: `φ` has the value as its first variable and the argument as its
second. -/
lemma exists_repl {α : Type} (p : α → M) (hp : ∀ a, p a ∈ N) (φ : setLang.BoundedFormula α 2)
    {a : M} (ha : a ∈ N) (h : ∀ x ∈ a, ∃ z ∈ N, ∀ y ∈ N, RelTrue N p φ ![y, x] ↔ y = z) :
    ∃ b ∈ N, ∀ y ∈ N, y ∈ b ↔ ∃ x ∈ a, RelTrue N p φ ![y, x] := by
  -- a set `Y ∈ N` containing all the values
  have hdef : ℒₛₑₜ-relation (fun x y : M => RelTrue N p φ ![y, x]) :=
    ((relTrue_definable hN.definable φ p).retraction (![1, 0] : Fin 2 → Fin 2)).of_iff fun v =>
      iff_of_eq (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  obtain ⟨Y, hY, hYv⟩ := hN.coll a _ hdef fun x hx => by
    obtain ⟨z, hz, hzx⟩ := h x hx
    exact ⟨z, hz, (hzx z hz).2 rfl⟩
  obtain ⟨S, hS, hS'⟩ := hN.exists_truthSet p hp φ (hN.union_mem ha hY)
  let T : M := domain (S ∩ ((({∅} : M) ×ˢ Y : M) ×ˢ a))
  have hT : T ∈ N := hN.domain_mem
    (hN.inter_mem hS (hN.prod_mem (hN.prod_mem (hN.singleton_mem hN.empty_mem) hY) ha))
  obtain ⟨b, hb, hbT⟩ := hN.exists_section hT hY
  refine ⟨b, hb, fun y hy => (hbT y).trans ?_⟩
  have key : ∀ x ∈ a, y ∈ Y → (⟨⟨∅, y⟩ₖ, x⟩ₖ ∈ S ↔ RelTrue N p φ ![y, x]) := fun x hx hyY => by
    have := hS' ![y, x] (Fin.forall_fin_two.2 ⟨by simp [hyY], by simp [hx]⟩)
    simpa [env] using this
  constructor
  · rintro ⟨hyY, hyT⟩
    obtain ⟨x, hx⟩ := mem_domain_iff.1 hyT
    simp only [mem_inter_iff, kpair_mem_iff] at hx
    exact ⟨x, hx.2.2, (key x hx.2.2 hyY).1 hx.1⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨y', hy', hxy'⟩ := hYv x hx
    obtain ⟨z, -, hz⟩ := h x hx
    obtain rfl : y = y' := ((hz y hy).1 hxy).trans ((hz y' (hN.trans hY hy')).1 hxy').symm
    exact ⟨hy', mem_domain_iff.2 ⟨x, by simp [hy', hx, (key x hx hy').2 hxy]⟩⟩

/-- **A criterion for models of ZF**, in the style of Jech, *Set Theory*, Theorem 13.9: an inner
class satisfies every axiom of ZF. -/
theorem models_ZF : Inner N ⊨ ZF := by
  have trans : ∀ (a : Inner N) {x : M}, x ∈ a.val → x ∈ N := fun a _ h => hN.trans a.property h
  refine (FirstOrder.Language.Theory.model_iff _).2 fun σ hσ => ?_
  cases hσ with
  | extensionality =>
    refine realize_extensionalityAx.2 fun a b h => Inner.ext (mem_ext_iff.2 fun x => ?_)
    exact ⟨fun hx => Inner.rel_iff.1 ((h ⟨x, trans a hx⟩).1 (Inner.rel_iff.2 hx)),
      fun hx => Inner.rel_iff.1 ((h ⟨x, trans b hx⟩).2 (Inner.rel_iff.2 hx))⟩
  | foundation =>
    refine realize_foundationAx.2 fun a ⟨x, hx⟩ => ?_
    have : IsNonempty a.val := ⟨x.val, Inner.rel_iff.1 hx⟩
    obtain ⟨y, hy, hmin⟩ := SetTheory.foundation a.val
    exact ⟨⟨y, trans a hy⟩, Inner.rel_iff.2 hy, fun z hz hzy =>
      hmin z.val (Inner.rel_iff.1 hz) (Inner.rel_iff.1 hzy)⟩
  | pairing =>
    refine realize_pairingAx.2 fun a b => ⟨⟨_, hN.doubleton_mem a.property b.property⟩, fun x => ?_⟩
    rw [Inner.rel_iff, mem_iff_mem, mem_doubleton_iff, Inner.val_inj, Inner.val_inj]
  | union =>
    refine realize_unionAx.2 fun a => ⟨⟨_, hN.sUnion_mem a.property⟩, fun x => ?_⟩
    rw [Inner.rel_iff, mem_iff_mem, mem_sUnion_iff]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨⟨y, trans a hy⟩, Inner.rel_iff.2 hy, Inner.rel_iff.2 hxy⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y.val, Inner.rel_iff.1 hy, Inner.rel_iff.1 hxy⟩
  | powerset =>
    refine realize_powersetAx.2 fun a => ?_
    obtain ⟨X, hX⟩ := separation_exists (℘ a.val) (fun x => x ∈ N) hN.definable
    obtain ⟨Y, hY, hXY⟩ := hN.almost_universal (X := X) fun x hx => ((hX x).1 hx).2
    -- the formula `∀ z, z ∈ x → z ∈ a`, with the parameter `a`
    let φ : setLang.BoundedFormula Unit 1 := .all (.imp
      (.rel (SetRel.mem : setLang.Relations 2) ![.var (.inr 1), .var (.inr 0)])
      (.rel (SetRel.mem : setLang.Relations 2) ![.var (.inr 1), .var (.inl ())]))
    obtain ⟨b, hb, h⟩ := hN.exists_sep (fun _ : Unit => a.val) (fun _ => a.property) φ hY
    refine ⟨⟨b, hb⟩, fun x => ?_⟩
    have hφ : RelTrue N (fun _ : Unit => a.val) φ ![x.val] ↔ ∀ z ∈ N, z ∈ x.val → z ∈ a.val :=
      forall₂_congr fun z _ => imp_congr (relTrue_mem_iff _ _ _) (relTrue_mem_iff _ _ _)
    rw [Inner.rel_iff, mem_iff_mem, h, hφ]
    constructor
    · rintro ⟨-, h⟩ y hy
      exact Inner.rel_iff.2 (h y.val y.property (Inner.rel_iff.1 hy))
    · intro h
      have hxa : ∀ z ∈ x.val, z ∈ a.val := fun z hz =>
        Inner.rel_iff.1 (h ⟨z, trans x hz⟩ (Inner.rel_iff.2 hz))
      exact ⟨hXY _ ((hX _).2 ⟨mem_power_iff.2 hxa, x.property⟩), fun z _ hz => hxa z hz⟩
  | infinity =>
    obtain ⟨w, hw, h0, hs⟩ := hN.inf
    refine realize_infinityAx.2 ⟨⟨w, hw⟩, ⟨⟨∅, hN.empty_mem⟩, Inner.rel_iff.2 h0, fun x hx => ?_⟩,
      fun n hn => ⟨⟨succ n.val, hN.trans hw (hs _ (Inner.rel_iff.1 hn))⟩,
        Inner.rel_iff.2 (hs _ (Inner.rel_iff.1 hn)), fun x => ?_⟩⟩
    · exact not_mem_empty (show x.val ∈ (∅ : M) from Inner.rel_iff.1 hx)
    · have h : x.val ∈ succ n.val ↔ x.val = n.val ∨ x.val ∈ n.val := mem_succ_iff
      exact Inner.rel_iff.trans (h.trans (or_comm.trans
        (or_congr Inner.rel_iff.symm Inner.val_inj)))
  | @separation n φ =>
    refine (realize_separationAx φ).2 fun ps a => ?_
    let ψ : setLang.BoundedFormula (Fin n) 1 :=
      FirstOrder.Language.BoundedFormula.relabel (n := 1) (k := 0) (Sum.map id fun _ => 0) φ
    obtain ⟨b, hb, h⟩ := hN.exists_sep (fun i => (ps i).val) (fun i => (ps i).property) ψ a.property
    refine ⟨⟨b, hb⟩, fun x => ?_⟩
    rw [Inner.rel_iff, Inner.rel_iff, mem_iff_mem, h]
    refine and_congr_right fun _ => ?_
    have h₁ := relTrue_iff ψ ps ![x]
    have h₂ : (fun i => ((![x] : Fin 1 → Inner N) i).val) = ![x.val] := by
      funext i; simp
    rw [h₂] at h₁
    rw [h₁]
    unfold ψ
    rw [FirstOrder.Language.BoundedFormula.realize_relabel]
    refine iff_of_eq (congrArg₂ _ (funext ?_) (Subsingleton.elim _ _))
    rintro (i | i) <;> simp
  | @replacement n φ =>
    refine (realize_replacementAx φ).2 fun ps a hfun => ?_
    let ψ : setLang.BoundedFormula (Fin n) 2 :=
      FirstOrder.Language.BoundedFormula.relabel (n := 2) (k := 0)
        (Sum.map id fun b => cond b 0 1) φ
    have hψ : ∀ x y : Inner N, RelTrue N (fun i => (ps i).val) ψ ![y.val, x.val] ↔
        φ.Realize (Sum.elim ps fun b => cond b y x) := fun x y => by
      have h₁ := relTrue_iff ψ ps ![y, x]
      have h₂ : (fun i => ((![y, x] : Fin 2 → Inner N) i).val) = ![y.val, x.val] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      rw [h₂] at h₁
      rw [h₁]
      unfold ψ
      rw [FirstOrder.Language.BoundedFormula.realize_relabel]
      refine iff_of_eq (congrArg₂ _ (funext ?_) (Subsingleton.elim _ _))
      rintro (i | b)
      · simp
      · cases b <;> simp
    obtain ⟨b, hb, h⟩ := hN.exists_repl (fun i => (ps i).val) (fun i => (ps i).property) ψ
      a.property fun x hx => by
        obtain ⟨z, hz⟩ := hfun ⟨x, trans a hx⟩ (Inner.rel_iff.2 hx)
        refine ⟨z.val, z.property, fun y hy => ?_⟩
        rw [hψ ⟨x, trans a hx⟩ ⟨y, hy⟩, hz, ← Inner.val_inj]
    refine ⟨⟨b, hb⟩, fun y => ?_⟩
    rw [Inner.rel_iff, mem_iff_mem, h _ y.property]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, trans a hx⟩, Inner.rel_iff.2 hx, (hψ ⟨x, trans a hx⟩ y).1 hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x.val, Inner.rel_iff.1 hx, (hψ x y).2 hxy⟩

end IsInnerClass

end inner

/-! ### `L(B)` is an inner class -/

section constructible

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If some ordinal has a definable property, there is a least one. -/
lemma exists_least_ordinal (P : M → Prop) (hP : ℒₛₑₜ-predicate P) (h : ∃ α, IsOrdinal α ∧ P α) :
    ∃! α, IsOrdinal α ∧ P α ∧ ∀ β ∈ α, ¬ P β := by
  obtain ⟨α, hα, hPα⟩ := h
  obtain ⟨β, hβ, hmin⟩ := exists_minimal P hP ⟨IsOrdinal.toOrdinal α, hPα⟩
  refine ⟨β.val, ⟨β.ordinal, hβ, fun γ hγ hPγ => ?_⟩, fun γ ⟨hγ, hPγ, hγm⟩ => ?_⟩
  · have hγo : IsOrdinal γ := IsOrdinal.of_mem hγ
    exact mem_irrefl γ (hmin (IsOrdinal.toOrdinal γ) hPγ γ hγ)
  · rcases IsOrdinal.subset_iff.1 (hmin (IsOrdinal.toOrdinal γ) hPγ) with h | h
    · exact h.symm
    · exact absurd hβ (hγm _ h)

/-- If each `e ∈ P` has some `x ∈ L(B)` with `Ψ e x`, one level contains such an `x` for each `e`.
-/
lemma exists_level_coll (B P : M) (Ψ : M → M → Prop) (hΨ : ℒₛₑₜ-relation Ψ)
    (h : ∀ e ∈ P, ∃ x, InL B x ∧ Ψ e x) :
    ∃ α, IsOrdinal α ∧ ∀ e ∈ P, ∃ x ∈ level B α, Ψ e x := by
  -- the least level containing some `x` with `Ψ e x`
  let Q : M → M → Prop := fun e α => ∃ x ∈ level B α, Ψ e x
  have hQ : ℒₛₑₜ-relation Q := by unfold Q; definability
  have huniq : ∀ e ∈ P, ∃! α, IsOrdinal α ∧ Q e α ∧ ∀ β ∈ α, ¬ Q e β := fun e he => by
    obtain ⟨x, ⟨α, hα, hx⟩, hex⟩ := h e he
    exact exists_least_ordinal (Q e) (by definability) ⟨α, hα, x, hx, hex⟩
  obtain ⟨Z, hZ⟩ := replacement_rel_exists_of_mem_existsUnique P _ huniq (by definability)
  have hσ : IsOrdinal (⋃ˢ Z) := IsOrdinal.sUnion fun α hα => by
    obtain ⟨e, -, hα, -⟩ := (hZ α).1 hα
    exact hα
  refine ⟨⋃ˢ Z, hσ, fun e he => ?_⟩
  obtain ⟨α, ⟨hα, ⟨x, hx, hex⟩, hmin⟩, -⟩ := huniq e he
  have hαZ : α ∈ Z := (hZ α).2 ⟨e, he, hα, ⟨x, hx, hex⟩, hmin⟩
  refine ⟨x, ?_, hex⟩
  rcases IsOrdinal.subset_iff.1 (subset_sUnion_of_mem hαZ) with h | h
  · exact h ▸ hx
  · exact level_subset_of_mem hσ h x hx

/-- `L(B)` satisfies the collection property. -/
lemma inL_coll (B P : M) (Ψ : M → M → Prop) (hΨ : ℒₛₑₜ-relation Ψ)
    (h : ∀ e ∈ P, ∃ x, InL B x ∧ Ψ e x) : ∃ Y, InL B Y ∧ ∀ e ∈ P, ∃ x ∈ Y, Ψ e x :=
  let ⟨_, hα, h⟩ := exists_level_coll B P Ψ hΨ h
  ⟨_, inL_level hα, h⟩

/-- `S(ω)` is inductive. -/
lemma isInductive_level_omega (B : M) : SetTheory.IsInductive (level B ω) := by
  have hω : IsOrdinal (ω : M) := IsOrdinal.ω
  have key : ∀ n ∈ (ω : M), ∀ x ∈ succ (level B n), ∀ y ∈ succ (level B n), ∀ z, IsOp z x y →
      z ∈ level B (succ n) := fun n hn x hx y hy z h =>
    step_level_subset (IsOrdinal.nat (ω_succ_closed hn)) (mem_succ_self n) z
      (mem_step_of_isOp hx hy h)
  constructor
  · refine level_subset_of_mem hω (ω_succ_closed (empty_mem_ω)) _ (key ∅ empty_mem_ω
      (level B ∅) (mem_succ_self _) (level B ∅) (mem_succ_self _) ∅ ?_)
    have : (∅ : M) = level B ∅ \ level B ∅ := by ext z; simp
    simp [IsOp, ← this]
  · intro x hx
    obtain ⟨n, hn, hx⟩ : ∃ n ∈ (ω : M), x ∈ level B n := by
      rcases (mem_level_iff hω).1 hx with hx | ⟨n, hn, hx⟩
      · exact ⟨∅, empty_mem_ω, base_subset_level IsOrdinal.empty x hx⟩
      · exact ⟨_, ω_succ_closed hn,
          step_level_subset (IsOrdinal.nat (ω_succ_closed hn)) (mem_succ_self n) x hx⟩
    -- `x ∪ {x} = ⋃ {x, {x, x}}`
    have up : ∀ m : M, ∀ y ∈ level B m, y ∈ succ (level B m) := fun m y hy =>
      mem_succ_iff.2 (.inr hy)
    have hn₁ := ω_succ_closed hn
    have hn₂ := ω_succ_closed hn₁
    have h₁ : doubleton x x ∈ level B (succ n) :=
      key n hn x (up n x hx) x (up n x hx) _ (by simp [IsOp])
    have h₀ : x ∈ level B (succ n) := key n hn x (up n x hx) x (up n x hx) _ (.inl rfl)
    have h₂ : doubleton x (doubleton x x) ∈ level B (succ (succ n)) :=
      key _ hn₁ x (up _ x h₀) _ (up _ _ h₁) _ (by simp [IsOp])
    have h₃ : succ x ∈ level B (succ (succ (succ n))) := by
      refine key _ hn₂ _ (up _ _ h₂) _ (up _ _ h₂) _ (.inr (.inr (.inl ?_)))
      ext z; simp [mem_sUnion_iff, mem_succ_iff, or_comm]
    exact level_subset_of_mem hω (ω_succ_closed hn₂) _ h₃

theorem isInnerClass_inL {B : M} (hB : IsTransitive B) : IsInnerClass {x : M | InL B x} where
  definable := by
    have : ℒₛₑₜ-predicate (fun x => InL B x) := by definability
    exact this
  trans hx hy := InL.of_mem hB hx hy
  op hx hy h := InL.of_isOp hx hy h
  inf := ⟨_, inL_level IsOrdinal.ω, isInductive_level_omega B⟩
  coll P Ψ hΨ h := inL_coll B P Ψ hΨ h

lemma isInnerClass_inLReal (D R : M) : IsInnerClass {x : M | InLReal D R x} := by
  have : {x : M | InLReal D R x} =
      {x | InL (TransitiveClosure.transClosure ({D, R} : M)) x} := by
    ext x; exact inLReal_iff
  rw [this]
  exact isInnerClass_inL TransitiveClosure.isTransitive_transClosure

end constructible

/-- **`L(D, ℝ)` satisfies ZF.** -/
theorem LReal.models_ZF (hM : M ⊨ ZF) (D R : M) : LReal D R ⊨ ZF :=
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  (isInnerClass_inLReal D R).models_ZF

/-! ### Ordinals -/

section ordinals

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- A transitive class computes correctly which of its elements are ordinals. -/
lemma Inner.isOrdinal_iff {N : Set M} (hN : ∀ {x y : M}, x ∈ N → y ∈ x → y ∈ N) (x : Inner N) :
    IsOrdinal x ↔ IsOrdinal x.val := by
  simp only [SetTheory.isOrdinal_iff, isTransitive_def, subset_def]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun y hy z hz => ?_, fun y hy z hz => ?_⟩
    · have hyN := hN x.property hy
      exact h₁ ⟨y, hyN⟩ (Inner.mem_iff.2 hy) ⟨z, hN hyN hz⟩ (Inner.mem_iff.2 hz) |> Inner.mem_iff.1
    · have := h₂ ⟨y, hN x.property hy⟩ (Inner.mem_iff.2 hy)
        ⟨z, hN x.property hz⟩ (Inner.mem_iff.2 hz)
      simpa [Inner.mem_iff] using this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun y hy z hz => ?_, fun y hy z hz => ?_⟩
    · exact Inner.mem_iff.2 (h₁ _ (Inner.mem_iff.1 hy) _ (Inner.mem_iff.1 hz))
    · have := h₂ _ (Inner.mem_iff.1 hy) _ (Inner.mem_iff.1 hz)
      simpa [Inner.mem_iff, ← Inner.val_inj] using this

/-- An inner class contains all ordinals. -/
theorem IsInnerClass.ordinal_mem {N : Set M} (hN : IsInnerClass N) {α : M} (hα : IsOrdinal α) :
    α ∈ N := by
  by_contra hαN
  have hNd := hN.definable
  -- the least ordinal `δ` not in `N`
  obtain ⟨δ, ⟨hδ, hδN, hmin⟩, -⟩ := exists_least_ordinal (fun α => ¬ α ∈ N) (by definability)
    ⟨α, hα, hαN⟩
  obtain ⟨Y, hY, hδY⟩ := hN.almost_universal (X := δ) fun x hx => not_not.1 (hmin x hx)
  -- `δ` is the set of ordinals in `Y`, as computed in `N`
  have : Nonempty (Inner N) := ⟨⟨Y, hY⟩⟩
  have := ToFoundation.models_ZF hN.models_ZF
  obtain ⟨O, hO⟩ := separation_exists (⟨Y, hY⟩ : Inner N) (fun x => IsOrdinal x) (by definability)
  refine hδN ((?_ : O.val = δ) ▸ O.property)
  ext x
  constructor
  · intro hx
    have hxN := hN.trans O.property hx
    have hxo : IsOrdinal x := (Inner.isOrdinal_iff hN.trans ⟨x, hxN⟩).1
      ((hO ⟨x, hxN⟩).1 (Inner.mem_iff.2 hx)).2
    rcases IsOrdinal.mem_trichotomy (α := x) (β := δ) with h | rfl | h
    · exact h
    · exact absurd hxN hδN
    · exact absurd (hN.trans hxN h) hδN
  · intro hx
    have hxN : x ∈ N := not_not.1 (hmin x hx)
    exact Inner.mem_iff.1 ((hO ⟨x, hxN⟩).2 ⟨Inner.mem_iff.2 (hδY x hx),
      (Inner.isOrdinal_iff hN.trans ⟨x, hxN⟩).2 (IsOrdinal.of_mem hx)⟩)

/-- `L(D, ℝ)` contains all ordinals. -/
theorem inLReal_ordinal (D R : M) {α : M} (hα : IsOrdinal α) : InLReal D R α :=
  (isInnerClass_inLReal D R).ordinal_mem hα

end ordinals

end ADPlus
