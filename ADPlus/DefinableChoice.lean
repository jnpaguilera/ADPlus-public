import ADPlus.Woodin
import ADPlus.AlgebraCalculus
import ADPlus.ShiftedGames

/-!
# Choice inside `OD p`

* `IsDefClosed.exists_graph_mem`: a function that is definable from parameters in a definably
  closed class `K`, restricted to a member of `K`, belongs to `K`.
* `OD.choice`: a family of nonempty definable subclasses of `OD p`, indexed by a member of `OD p`,
  has a choice function in `OD p`. It chooses the value of least index.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The restriction of a definable function to a member of `K` belongs to `K`. -/
theorem IsDefClosed.exists_graph_mem {K : Set M} (hK : IsDefClosed K) {X : M} (hX : X ∈ K)
    (G : M → M) (hG : KFun₁ K G) : ∃ f ∈ K, (∀ x ∈ X, f ‘ x = G x) ∧
      ∀ Y : M, (∀ x ∈ X, G x ∈ Y) → f ∈ Y ^ X := by
  have hGd : ℒₛₑₜ-function₁ G := KDef.definable hG
  obtain ⟨Z, hZ⟩ := replacement_exists X G hGd
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := X) (Y := Z) G hGd fun x hx => (hZ _).2 ⟨x, hx, rfl⟩
  have hfm : ∀ z, z ∈ f ↔ ∃ x ∈ X, z = ⟨x, G x⟩ₖ := fun z => by
    constructor
    · intro hz
      obtain ⟨x, hx, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf z hz)
      exact ⟨x, hx, by rw [((hfr _ _).1 hz).2]⟩
    · rintro ⟨x, hx, rfl⟩; exact (hfr _ _).2 ⟨hx, rfl⟩
  have hv : ∀ x ∈ X, f ‘ x = G x := fun x hx => value_eq hf ((hfr _ _).2 ⟨hx, rfl⟩)
  refine ⟨f, hK.mem_of_unique (P := fun f => ∀ z, z ∈ f ↔ ∃ x ∈ X, z = ⟨x, G x⟩ₖ)
    (by clear * - hX hG; kdefinability) hfm fun g hg => by ext z; rw [hg, hfm], hv, fun Y hY => ?_⟩
  exact mem_function_of_values (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
    fun x hx => (hv x hx).symm ▸ hY x hx

/-- **Choice in `OD p`.** -/
theorem OD.choice {p X : M} (hX : X ∈ OD p) (Q : M → M → Prop) (hQ : KDef₂ (OD p) Q)
    (h : ∀ a ∈ X, ∃ b ∈ OD p, Q a b) : ∃ f ∈ OD p, ∀ a ∈ X, f ‘ a ∈ OD p ∧ Q a (f ‘ a) := by
  have hp : KElem (OD p) p := .of_mem (self_mem_OD p)
  let G : M → M := fun a => the fun y => ∃ ξ, (IsOrdinal ξ ∧ y = enum p ξ ∧ Q a y) ∧
    ∀ η ∈ ξ, ¬ Q a (enum p η)
  have hG : KFun₁ (OD p) G := KFun.the (P := fun v y => ∃ ξ, (IsOrdinal ξ ∧ y = enum p ξ ∧
    Q (v 0) y) ∧ ∀ η ∈ ξ, ¬ Q (v 0) (enum p η)) (by clear * - hp hQ; kdefinability)
  have hQd : ℒₛₑₜ-relation Q := KDef.definable hQ
  have hval : ∀ a ∈ X, G a ∈ OD p ∧ Q a (G a) := fun a ha => by
    obtain ⟨b, ⟨ξ, hξ, rfl⟩, hb⟩ := h a ha
    obtain ⟨η, ⟨hη, h₁, h₂⟩, hu⟩ := exists_least_ordinal (fun ξ => Q a (enum p ξ))
      (by clear * - hQd; definability) ⟨ξ, hξ, hb⟩
    have : G a = enum p η := the_eq ⟨η, ⟨hη, rfl, h₁⟩, h₂⟩ (by
      rintro z ⟨ζ, ⟨hζ, rfl, h₃⟩, h₄⟩; rw [hu ζ ⟨hζ, h₃, h₄⟩])
    rw [this]; exact ⟨⟨η, hη, rfl⟩, h₁⟩
  obtain ⟨f, hf, hfv, -⟩ := (OD.isDefClosed p).exists_graph_mem hX G hG
  exact ⟨f, hf, fun a ha => by rw [hfv a ha]; exact hval a ha⟩

/-- Members of `OD p` given by an operation. -/
lemma OD.fun₁ {p a : M} (F : M → M) (hF : KFun₁ (OD p) F) (ha : a ∈ OD p) : F a ∈ OD p := by
  have := (OD.isDefClosed p).fun_mem (f := fun v : Fin 1 → M => F (v 0)) hF (v := ![a])
    (by simpa using ha)
  simpa using this

lemma OD.fun₂ {p a b : M} (F : M → M → M) (hF : KFun₂ (OD p) F) (ha : a ∈ OD p) (hb : b ∈ OD p) :
    F a b ∈ OD p := by
  have := (OD.isDefClosed p).fun_mem (f := fun v : Fin 2 → M => F (v 0) (v 1)) hF (v := ![a, b])
    (by simp [Fin.forall_fin_succ, ha, hb])
  simpa using this

lemma OD.omega (p : M) : (ω : M) ∈ OD p := ordinal_mem_OD p IsOrdinal.ω

lemma OD.nat {p n : M} (hn : n ∈ (ω : M)) : n ∈ OD p := ordinal_mem_OD p (IsOrdinal.nat hn)

/-- The set of finite sequences of natural numbers and its elements are in `OD p`. -/
lemma OD.seqs (p : M) : finSeq (ω : M) ∈ OD p := OD.fun₁ finSeq (by kdefinability) (OD.omega p)

lemma OD.seq {p s : M} (hs : s ∈ finSeq (ω : M)) : s ∈ OD p :=
  OD.finSeq_mem (fun _ hn => OD.nat hn) s hs

end ADPlus
