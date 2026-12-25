import ADPlus.KDefLibrary
import ADPlus.Hierarchy

/-!
# Classes closed under definability

Let `K` be a class of `M`, not necessarily transitive, that is closed under the operations `IsOp`
and cofinal: every set is a subset of a member of `K`. Then every element of `M` that is defined in
`M` by a formula with parameters from `K` belongs to `K` (`IsDefClosed.mem_of_unique`), and so does
every subset of a member of `K` defined in this way (`IsDefClosed.sep_mem`). The class of sets that
are definable from ordinals and a given set is an example.

The proof does not use the reflection theorem. For every formula and every `A ∈ K`, the set of
sequences from `A` that satisfy the formula in `M` belongs to `K`, by induction on the formula; at a
quantifier, a set containing witnesses is found by Collection and enlarged to a member of `K`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- `K` is closed under the operations, and every set is a subset of a member of `K`. -/
structure IsDefClosed (K : Set M) : Prop where
  op : ∀ {x y z : M}, x ∈ K → y ∈ K → IsOp z x y → z ∈ K
  cof : ∀ Y : M, ∃ Z ∈ K, Y ⊆ Z

namespace IsDefClosed

variable {k : ℕ} (hK : IsDefClosed K)

include hK

lemma doubleton_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : doubleton x y ∈ K :=
  hK.op hx hy (by simp [IsOp])
lemma sUnion_mem {x : M} (hx : x ∈ K) : ⋃ˢ x ∈ K := hK.op hx hx (by simp [IsOp])
lemma sdiff_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : x \ y ∈ K := hK.op hx hy (by simp [IsOp])
lemma prod_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : x ×ˢ y ∈ K := hK.op hx hy (by simp [IsOp])
lemma domain_mem {x : M} (hx : x ∈ K) : domain x ∈ K := hK.op hx hx (by simp [IsOp])
lemma sndOp_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : sndOp x y ∈ K := hK.op hx hy (by simp [IsOp])
lemma liftOp_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : liftOp x y ∈ K :=
  hK.op hx hy (by simp [IsOp])
lemma memOp_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : memOp x y ∈ K := hK.op hx hy (by simp [IsOp])

lemma union_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : x ∪ y ∈ K :=
  hK.sUnion_mem (hK.doubleton_mem hx hy)

lemma inter_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : x ∩ y ∈ K := by
  have : x ∩ y = x \ (x \ y) := by ext z; simp +contextual
  exact this ▸ hK.sdiff_mem hx (hK.sdiff_mem hx hy)

lemma singleton_mem {x : M} (hx : x ∈ K) : ({x} : M) ∈ K := hK.doubleton_mem hx hx

lemma empty_mem : (∅ : M) ∈ K := by
  obtain ⟨x, hx, -⟩ := hK.cof ∅
  have := hK.sdiff_mem hx hx
  rwa [show x \ x = (∅ : M) from by ext z; simp] at this

lemma kpair_mem {x y : M} (hx : x ∈ K) (hy : y ∈ K) : (⟨x, y⟩ₖ : M) ∈ K := by
  rw [kpair_eq_doubleton]
  exact hK.doubleton_mem (hK.doubleton_mem hx hx) (hK.doubleton_mem hx hy)

lemma pw_mem {A : M} (hA : A ∈ K) (k : ℕ) : pw A k ∈ K := by
  induction k with
  | zero => exact hK.singleton_mem hK.empty_mem
  | succ k ih => exact hK.prod_mem ih hA

/-- The graph of a term, as a function of the variables, restricted to a set. -/
lemma exists_term {α : Type} (p : α → M) (hp : ∀ a, p a ∈ K) {A : M} (hA : A ∈ K) {k : ℕ}
    (t : setLang.Term (α ⊕ Fin k)) :
    ∃ T ∈ K, ∀ v : Fin k → M, (∀ i, v i ∈ A) →
      ∀ y, ⟨env v, y⟩ₖ ∈ T ↔ y = t.realize (Sum.elim p v) := by
  cases t with
  | func f _ => exact f.elim
  | var a =>
    rcases a with a | i
    · refine ⟨pw A k ×ˢ ({p a} : M), hK.prod_mem (hK.pw_mem hA k) (hK.singleton_mem (hp a)),
        fun v hv y => ?_⟩
      simp [env_mem_pw_iff.2 hv]
    · induction k with
      | zero => exact i.elim0
      | succ k ih =>
        refine Fin.lastCases ?_ (fun i => ?_) i
        · refine ⟨sndOp (pw A k) A, hK.sndOp_mem (hK.pw_mem hA k) hA, fun v hv y => ?_⟩
          simp only [mem_sndOp_iff, env, kpair_iff, FirstOrder.Language.Term.realize_var,
            Sum.elim_inr]
          constructor
          · rintro ⟨a, -, b, -, ⟨-, hb⟩, rfl⟩; exact hb.symm
          · rintro rfl
            exact ⟨_, env_mem_pw_iff.2 fun i => hv i.castSucc, _, hv (Fin.last k), ⟨rfl, rfl⟩, rfl⟩
        · obtain ⟨T, hT, h⟩ := ih i
          refine ⟨liftOp T A, hK.liftOp_mem hT hA, fun v hv y => ?_⟩
          simp only [mem_liftOp_iff, env, kpair_iff, FirstOrder.Language.Term.realize_var,
            Sum.elim_inr]
          have h' := h (fun i => v i.castSucc) (fun i => hv i.castSucc) y
          simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr] at h'
          rw [← h']
          constructor
          · rintro ⟨a, b, -, c, hac, ⟨rfl, -⟩, rfl⟩; exact hac
          · intro hy
            exact ⟨_, _, hv (Fin.last k), y, hy, ⟨rfl, rfl⟩, rfl⟩

omit hK [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma huniv : ℒₛₑₜ-predicate (fun x : M => x ∈ (Set.univ : Set M)) :=
  (Language.Definable.const True).of_iff fun v => by simp

omit hK [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Truth relativized to the class of all sets is truth in `M`. -/
lemma relTrue_univ {α : Type} (φ : setLang.BoundedFormula α k) (p : α → M) (v : Fin k → M) :
    RelTrue Set.univ p φ v ↔ φ.Realize p v := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s => exact Iff.rfl
  | rel R ts => exact Iff.rfl
  | imp φ ψ h₁ h₂ => exact imp_congr (h₁ v) (h₂ v)
  | all φ h => exact ⟨fun H x => (h _).1 (H x trivial), fun H x _ => (h _).2 (H x)⟩

/-- **Truth sets belong to `K`**: for every formula with parameters in `K` and every `A ∈ K`, some
set in `K` contains the code of a sequence `v` of elements of `A` exactly when the formula is true
of `v` in `M`. -/
theorem exists_truthSet {α : Type} (p : α → M) (hp : ∀ a, p a ∈ K) {k : ℕ}
    (φ : setLang.BoundedFormula α k) {A : M} (hA : A ∈ K) :
    ∃ S ∈ K, ∀ v : Fin k → M, (∀ i, v i ∈ A) → (env v ∈ S ↔ RelTrue Set.univ p φ v) := by
  induction φ generalizing A with
  | falsum => exact ⟨∅, hK.empty_mem, fun v _ => by simp [RelTrue]⟩
  | equal t s =>
    obtain ⟨T, hT, hT'⟩ := hK.exists_term p hp hA t
    obtain ⟨S, hS, hS'⟩ := hK.exists_term p hp hA s
    refine ⟨_, hK.domain_mem (hK.inter_mem hT hS), fun v hv => ?_⟩
    simp [mem_domain_iff, hT' v hv, hS' v hv, RelTrue]
  | rel R ts =>
    cases R with
    | mem =>
      obtain ⟨T, hT, hT'⟩ := hK.exists_term p hp hA (ts 0)
      obtain ⟨S, hS, hS'⟩ := hK.exists_term p hp hA (ts 1)
      refine ⟨_, hK.memOp_mem hT hS, fun v hv => ?_⟩
      rw [relTrue_mem_iff]
      simp [mem_memOp_iff, hT' v hv, hS' v hv]
  | @imp k φ ψ h₁ h₂ =>
    obtain ⟨S₁, hS₁, h₁⟩ := h₁ hA
    obtain ⟨S₂, hS₂, h₂⟩ := h₂ hA
    refine ⟨_, hK.sdiff_mem (hK.pw_mem hA k) (hK.sdiff_mem hS₁ hS₂), fun v hv => ?_⟩
    simp [env_mem_pw_iff.2 hv, h₁ v hv, h₂ v hv, RelTrue]
  | @all k φ h =>
    -- a set `Y ∈ N` containing a counterexample for each sequence that has one
    let Ψ : M → M → Prop := fun e x => ¬ RelTrue Set.univ p φ (Fin.snoc (dec k e) x)
    have hΨ : ℒₛₑₜ-relation Ψ := by
      refine Language.Definable.not ?_
      refine Language.Definable.substitution
        (f := (Fin.snoc (fun i v => dec k (v 0) i) (fun v => v 1) :
          Fin (k + 1) → (Fin 2 → M) → M)) (relTrue_definable huniv φ p) (fun i => ?_)
        |>.of_iff fun v => iff_of_eq (congrArg _ (funext fun i => ?_))
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := M) (k := 2) 1
        · have := dec_definable (M := M) k i
          simpa using Language.DefinableFunction₁.comp (F := fun e : M => dec k e i)
            (Language.DefinableFunction.projection (k := 2) 0)
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    obtain ⟨P, hP⟩ := separation_exists (pw A k) (fun e => ∃ x, x ∈ (Set.univ : Set M) ∧ Ψ e x)
      (exists_mem_definable huniv hΨ)
    obtain ⟨Y₀, hYΨ₀⟩ := exists_collection P Ψ hΨ fun e he =>
      ((hP e).1 he).2.imp fun _ h => h.2
    obtain ⟨Y, hY, hYY⟩ := hK.cof Y₀
    have hYΨ : ∀ e ∈ P, ∃ x ∈ Y, Ψ e x := fun e he =>
      (hYΨ₀ e he).imp fun x hx => ⟨hYY x hx.1, hx.2⟩
    obtain ⟨S, hS, hS'⟩ := h (hK.union_mem hA hY)
    refine ⟨_, hK.sdiff_mem (hK.pw_mem hA k) (hK.domain_mem
      (hK.sdiff_mem (hK.prod_mem (hK.pw_mem hA k) hY) hS)),
      fun v hv => ?_⟩
    have hvS : ∀ x ∈ Y, (⟨env v, x⟩ₖ ∈ S ↔ RelTrue Set.univ p φ (Fin.snoc v x)) := fun x hx => by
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
      exact (hvS x hx).2 (H x trivial)

/-- Reading off a set from a set of codes of one-element sequences. -/
lemma exists_section {T Y : M} (hT : T ∈ K) (hY : Y ∈ K) :
    ∃ b ∈ K, ∀ y, y ∈ b ↔ y ∈ Y ∧ ⟨∅, y⟩ₖ ∈ T := by
  -- `⋃ ⋃ U` consists of the desired elements, and possibly `∅`
  let U : M := T ∩ (({∅} : M) ×ˢ Y)
  have hU : U ∈ K := hK.inter_mem hT (hK.prod_mem (hK.singleton_mem hK.empty_mem) hY)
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
  · refine ⟨_, hK.sUnion_mem (hK.sUnion_mem hU), fun y => ?_⟩
    rw [hUU, ← hmem]
    constructor
    · rintro (⟨-, -, rfl⟩ | h); exacts [h0, h]
    · exact .inr
  · refine ⟨_, hK.sdiff_mem (hK.sUnion_mem (hK.sUnion_mem hU)) (hK.singleton_mem hK.empty_mem),
      fun y => ?_⟩
    rw [mem_sdiff_iff, hUU, ← hmem, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, -, rfl⟩ | h, hy⟩; exacts [absurd rfl hy, h]
    · intro h
      exact ⟨.inr h, by rintro rfl; exact h0 h⟩

/-- **Separation**: `{x ∈ A : P x}` belongs to `K` if `A` does and `P` is definable from parameters
in `K`. The definition is evaluated in `M`. -/
theorem sep_mem {P : M → Prop} (hP : KDef₁ K P) {A : M} (hA : A ∈ K) :
    ∃ b ∈ K, ∀ x, x ∈ b ↔ x ∈ A ∧ P x := by
  classical
  obtain ⟨φ, hφ⟩ := hP
  -- name the finitely many parameters by natural numbers
  have : Inhabited K := ⟨⟨A, hA⟩⟩
  let e : ℕ → K := φ.enumerateFVar
  have hφ' : ∀ v, ((Rew.rewriteMap φ.idxOfFVar) ▹ φ).Eval v (fun i => (e i).val) ↔ P (v 0) :=
    fun v => by
      rw [← hφ, Semiformula.eval_rewriteMap]
      refine Semiformula.eval_iff_of_funEqOn φ fun a ha => ?_
      exact congrArg _
        (Semiformula.enumerateFVar_idxOfFVar (Semiformula.mem_fvarList_iff_fvar?.2 ha))
  obtain ⟨S, hS, h⟩ := hK.exists_truthSet (fun i => (e i).val) (fun i => (e i).property)
    (ToFoundation.translate ((Rew.rewriteMap φ.idxOfFVar) ▹ φ)) hA
  obtain ⟨b, hb, h'⟩ := hK.exists_section hS hA
  refine ⟨b, hb, fun x => ?_⟩
  rw [h' x]
  refine and_congr_right fun hx => ?_
  have h₁ := h ![x] (fun i => by simpa using hx)
  rw [show env ![x] = (⟨∅, x⟩ₖ : M) from by simp [env]] at h₁
  rw [h₁, relTrue_univ, ToFoundation.realize_translate, hφ']
  simp

/-- **Definability**: an element of `M` that is defined in `M` by a formula with parameters from `K`
belongs to `K`. -/
theorem mem_of_unique {P : M → Prop} (hP : KDef₁ K P) {x : M} (hx : P x) (hu : ∀ y, P y → y = x) :
    x ∈ K := by
  obtain ⟨Z, hZ, hxZ⟩ := hK.cof {x}
  obtain ⟨b, hb, h⟩ := hK.sep_mem hP hZ
  have : ⋃ˢ b = x := by
    ext z
    rw [mem_sUnion_iff]
    constructor
    · rintro ⟨y, hy, hz⟩; exact hu y ((h y).1 hy).2 ▸ hz
    · intro hz; exact ⟨x, (h x).2 ⟨hxZ x (by simp), hx⟩, hz⟩
  exact this ▸ hK.sUnion_mem hb

/-- The class `K` is closed under functions definable from parameters in `K`. -/
theorem fun_mem {f : (Fin k → M) → M} (hf : KFun K f) {v : Fin k → M} (hv : ∀ i, v i ∈ K) :
    f v ∈ K := by
  refine hK.mem_of_unique (P := fun y => y = f v) ?_ rfl fun y h => h
  exact KDef.substitution (l := 1) (f := (fun w => w 0) :> fun i _ => v i) hf fun i => by
    cases i using Fin.cases with
    | zero => exact KFun.projection 0
    | succ i => exact KFun.const (.of_mem (hv i))

end IsDefClosed

end ADPlus
