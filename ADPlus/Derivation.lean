import ADPlus.Hierarchy
import ADPlus.Sentences

/-!
# From truth in all models to a derivation

The main statement speaks about all models of ZF. Here it is proved equivalent to the existence of a
formal derivation from the axioms of ZF, in the sequent calculus of the Foundation library, whose
completeness theorem is used.

* `toFoundation` writes a formula of this project in Foundation's syntax, and `eval_toFoundation`
  proves that the meaning does not change.
* `ZF'` is this project's list of axioms in that syntax, together with the axioms of equality.
* `mainStatement_iff_derivable` and `mainStatement_iff_derivable_zf`: the main statement holds if
  and only if the sentence `AD_ℝ → (every set of reals is Suslin ∧ AD⁺)` is derivable from `ZF'`,
  and equivalently from Foundation's own `𝗭𝗙`.

The equivalence reduces the final derivation to `MainStatement`. Both sides are proved in
`MainTheorem.lean`.
-/

universe u

namespace ADPlus

namespace ToFoundation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- A variable of this project's language, in Foundation's syntax. -/
def toTerm {ξ : Type} {n : ℕ} : setLang.Term (ξ ⊕ Fin n) → SetTheorySemiterm ξ n
  | .var (.inl a) => .fvar a
  | .var (.inr i) => .bvar i.rev
  | .func f _ => f.elim

/-- A formula of this project's language, in Foundation's syntax. -/
def toFoundation {ξ : Type} : {n : ℕ} → setLang.BoundedFormula ξ n → SetTheorySemiformula ξ n
  | _, .falsum => ⊥
  | _, .equal t s => .rel .eq ![toTerm t, toTerm s]
  | _, .rel (l := 2) .mem ts => .rel .mem ![toTerm (ts 0), toTerm (ts 1)]
  | _, .imp φ ψ => toFoundation φ 🡒 toFoundation ψ
  | _, .all φ => .all (toFoundation φ)

variable {M : Type u} [setLang.Structure M]

lemma val_toTerm {ξ : Type} {n : ℕ} (t : setLang.Term (ξ ⊕ Fin n)) (e : ξ → M) (xs : Fin n → M) :
    (toTerm t).val (fun i => xs i.rev) e = t.realize (Sum.elim e xs) := by
  cases t with
  | var a => rcases a with a | i <;> simp [toTerm]
  | func f _ => exact f.elim

/-- The translation preserves truth. -/
theorem eval_toFoundation {ξ : Type} {n : ℕ} (φ : setLang.BoundedFormula ξ n) (e : ξ → M)
    (xs : Fin n → M) :
    (toFoundation φ).Eval (fun i => xs i.rev) e ↔ φ.Realize e xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [toFoundation, Semiformula.eval_rel', rel_eq_iff]
    exact iff_of_eq (congrArg₂ Eq (val_toTerm t e xs) (val_toTerm s e xs))
  | rel R ts =>
    cases R with
    | mem =>
      simp only [toFoundation, Semiformula.eval_rel', rel_mem_iff]
      refine (iff_of_eq (congrArg₂ Mem (val_toTerm (ts 0) e xs) (val_toTerm (ts 1) e xs))).trans ?_
      exact iff_of_eq (congrArg (FirstOrder.Language.Structure.RelMap (L := setLang) (M := M)
        SetRel.mem) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  | imp φ ψ h₁ h₂ =>
    refine Iff.trans ?_ (imp_congr (h₁ xs) (h₂ xs))
    simp [toFoundation]
  | all φ h =>
    refine forall_congr' fun x => ?_
    rw [cons_rev]
    exact h _

/-- A sentence of this project's language, in Foundation's syntax. -/
def toSentence (σ : setLang.Sentence) : SetTheorySentence := toFoundation σ

theorem models_toSentence [Nonempty M] (σ : setLang.Sentence) :
    M↓[ℒₛₑₜ] ⊧ toSentence σ ↔ M ⊨ σ := by
  rw [models_iff]
  refine Iff.trans (iff_of_eq ?_) (eval_toFoundation σ (default : Empty → M) ![])
  exact congrArg₂ (fun a b => Semiformula.Eval a b (toFoundation σ)) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- A structure of the Foundation library, as a structure for this project's language. -/
@[instance_reducible] def ofSetStructure (M : Type u) [FFL.SetStructure M] :
    setLang.Structure M where
  funMap f _ := f.elim
  RelMap | .mem, v => v 0 ∈ v 1

/-- The axioms of ZF of this project, in Foundation's syntax, with the axioms of equality. -/
def ZF' : SetTheory := 𝗘𝗤 ℒₛₑₜ ∪ toSentence '' ZF

instance : 𝗘𝗤 ℒₛₑₜ ⪯ ZF' := Entailment.WeakerThan.ofSubset Set.subset_union_left

/-- The implication `AD_ℝ → (every set of reals is Suslin ∧ AD⁺)`. -/
def mainSentence : setLang.Sentence := adRealSentence.imp conclusionSentence

lemma realize_mainSentence :
    M ⊨ mainSentence ↔ (ADReal M → AllSuslin M ∧ ADPlusAxiom M) := by
  rw [← realize_adRealSentence, ← realize_conclusionSentence]
  exact Iff.rfl

lemma models_ZF'_iff [Nonempty M] : M↓[ℒₛₑₜ] ⊧* ZF' ↔ M ⊨ ZF := by
  constructor
  · intro h
    refine (FirstOrder.Language.Theory.model_iff _).2 fun σ hσ => ?_
    exact (models_toSentence σ).1 (h.models_set (.inr ⟨σ, hσ, rfl⟩))
  · intro h
    refine ⟨fun {σ} hσ => ?_⟩
    rcases hσ with hσ | ⟨σ, hσ, rfl⟩
    · exact Theory.models M (𝗘𝗤 ℒₛₑₜ) hσ
    · exact (models_toSentence σ).2 (h.realize_of_mem σ hσ)

/-- Conversely to `models_ZF`: a model of Foundation's `𝗭𝗙` satisfies the axioms of this project. -/
theorem models_ZF_of_foundation [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : M ⊨ ZF := by
  have hN : IsInnerClass (Set.univ : Set M) :=
    { definable := (Language.Definable.const True).of_iff fun v => by simp
      trans := fun _ _ => trivial
      op := fun _ _ _ => trivial
      inf := ⟨ω, trivial, ω_isInductive⟩
      coll := fun P Ψ hΨ h => by
        obtain ⟨Y, hY⟩ := exists_collection P Ψ hΨ fun e he => (h e he).imp fun _ h => h.2
        exact ⟨Y, trivial, hY⟩ }
  have e : (setLang).Equiv (Inner (Set.univ : Set M)) M :=
    { toFun := Inner.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun f _ => f.elim
      map_rel' := fun _ _ => Iff.rfl }
  have := hN.models_ZF
  refine (FirstOrder.Language.Theory.model_iff _).2 fun σ hσ => ?_
  exact (FirstOrder.Language.StrongHomClass.realize_sentence e σ).1 (this.realize_of_mem σ hσ)

/-- **The main statement is equivalent to the existence of a formal derivation from ZF.** -/
theorem mainStatement_iff_derivable : MainStatement.{0} ↔ ZF' ⊢ toSentence mainSentence := by
  constructor
  · intro H
    refine SetTheory.complete ZF' _ fun M s hne hM => ?_
    let _ := ofSetStructure M
    exact (models_toSentence mainSentence).2 (realize_mainSentence.2 (H M (models_ZF'_iff.1 hM)))
  · intro H M _ _ hM
    have := models_ZF'_iff.2 hM
    exact realize_mainSentence.1 ((models_toSentence mainSentence).1
      (Theory.Proof.sound H ‹_›))

/-- The same with Foundation's own axioms of ZF. -/
theorem mainStatement_iff_derivable_zf : MainStatement.{0} ↔ 𝗭𝗙 ⊢ toSentence mainSentence := by
  constructor
  · intro H
    refine SetTheory.complete 𝗭𝗙 _ fun M s hne hM => ?_
    let _ := ofSetStructure M
    exact (models_toSentence mainSentence).2
      (realize_mainSentence.2 (H M (@models_ZF_of_foundation M _ _ hM)))
  · intro H M _ _ hM
    have := models_ZF hM
    exact realize_mainSentence.1 ((models_toSentence mainSentence).1
      (Theory.Proof.sound H ‹_›))

end ToFoundation

end ADPlus
