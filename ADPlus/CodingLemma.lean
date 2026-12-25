import ADPlus.Evaluation

/-!
# The Coding Lemma, and subsets of ordinals below `Θ`

This is part (3) of the manuscript's Lemma `loc`. Let `M` satisfy ZF + `AD`, and let `K` be a
transitive class that satisfies ZF and contains all reals of `M`, for example `K = L(D, ℝ)`. If `α <
Θ` in `K`, then `K` contains every subset of `α` in `M`, and `K` has a surjection from the reals
onto the power set of `α` (`Inner.power_ordinal`).

The manuscript uses the Moschovakis Coding Lemma. We prove a version of it without pointclasses. Let
`f` be a function from the reals onto an ordinal `γ`. Reals are used as codes with a tag, and `U` is
a fixed point of the following monotone clauses for the sets `U_x ⊆ γ` coded by reals `x`:

* tag `0`: `U_x = {f(x₁)} ∪ U_y` for `y = x₂`;
* tag `1`: `U_x` is the union of the sets `U_y` for `y = LI(x₁, w)`, over all reals `w`;
* tag `2`: `U_x` is the union of the sets `U_y` for `y = LII(x₁, d)`, over all codes `d` with tag
  `2` such that `d₁ = x₁` and `f(d₂) < f(x₂)`.

Then every subset of every `δ < γ` is of the form `U_x` (`coding_lemma`). The proof is Moschovakis's
game argument. The self-reference in the case that player II wins, for which one usually invokes the
recursion theorem, is built into the clause for the tag `2`. `AD` is used in `M` only.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

section coding

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The tag of the code `x`. -/
noncomputable def tag (j x : M) : M := (nth j x 0) ‘ 0
instance tag_definable : ℒₛₑₜ-function₂[M] tag := by unfold tag; definability

lemma two_ne_zero' : (2 : M) ≠ 0 := fun h => by
  have : (0 : M) ∈ (2 : M) := (mem_two_iff 0).2 (.inl rfl)
  exact mem_irrefl (0 : M) (h ▸ this)
lemma two_ne_one' : (2 : M) ≠ 1 := fun h => by
  have : (1 : M) ∈ (2 : M) := (mem_two_iff 1).2 (.inr rfl)
  exact mem_irrefl (1 : M) (h ▸ this)

lemma exists_tagged {j : M} (hj : IsCoding j) {n a b : M} (hn : n ∈ (ω : M))
    (ha : a ∈ (ω : M) ^ (ω : M)) (hb : b ∈ (ω : M) ^ (ω : M)) :
    ∃ x ∈ (ω : M) ^ (ω : M), tag j x = n ∧ nth j x 1 = a ∧ nth j x 2 = b := by
  obtain ⟨c, hc, hcr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n)
    (by definability) fun _ _ => hn
  obtain ⟨x, hx, h₀, h₁, h₂⟩ := exists_code₃ hj hc ha hb
  exact ⟨x, hx, by rw [tag, h₀]; exact value_eq hc ((hcr _ _).2 ⟨zero_mem_ω, rfl⟩), h₁, h₂⟩

/-- Knaster–Tarski for a definable monotone operator on the subsets of `A`. -/
theorem exists_fixed (A : M) (Φ : M → M → Prop) (hΦ : ℒₛₑₜ-relation Φ)
    (mono : ∀ S S' p : M, S ⊆ S' → Φ S p → Φ S' p) :
    ∃ U ⊆ A, ∀ p ∈ A, p ∈ U ↔ Φ U p := by
  obtain ⟨U, hU⟩ := separation_exists A
    (fun p => ∀ S, S ⊆ A → (∀ q ∈ A, Φ S q → q ∈ S) → p ∈ S) (by clear * - hΦ; definability)
  have hle : ∀ S, S ⊆ A → (∀ q ∈ A, Φ S q → q ∈ S) → U ⊆ S := fun S h h' p hp =>
    ((hU p).1 hp).2 S h h'
  have hUA : U ⊆ A := fun p hp => ((hU p).1 hp).1
  have h₁ : ∀ p ∈ A, Φ U p → p ∈ U := fun p hp h =>
    (hU p).2 ⟨hp, fun S hS hS' => hS' p hp (mono U S p (hle S hS hS') h)⟩
  refine ⟨U, hUA, fun p hp => ⟨fun h => ?_, h₁ p hp⟩⟩
  obtain ⟨V, hV⟩ := separation_exists A (fun q => Φ U q) (by clear * - hΦ; definability)
  have hVU : V ⊆ U := fun q hq => h₁ q ((hV q).1 hq).1 ((hV q).1 hq).2
  exact ((hV p).1 (hle V (fun q hq => ((hV q).1 hq).1)
    (fun q hq h => (hV q).2 ⟨hq, mono V U q hVU h⟩) p h)).2

/-- side conditions of the third clause -/
def Below (j f x d : M) : Prop :=
  tag j d = 2 ∧ nth j d 1 = nth j x 1 ∧ f ‘ (nth j d 2) ∈ f ‘ (nth j x 2)
instance below_definable : ℒₛₑₜ-relation₄[M] Below := by
  unfold Below; refine .and ?_ (.and ?_ ?_) <;> definability

/-- The right-hand sides of the three clauses. -/
def Clause (j c f U x β : M) : Prop :=
    (tag j x = 0 ∧ (β = f ‘ (nth j x 1) ∨ ⟨nth j x 2, β⟩ₖ ∈ U)) ∨
    (tag j x = 1 ∧ ∃ w ∈ (ω : M) ^ (ω : M), ⟨LI c (nth j x 1) w, β⟩ₖ ∈ U) ∨
    (tag j x = 2 ∧ ∃ d ∈ (ω : M) ^ (ω : M), Below j f x d ∧ ⟨LII c (nth j x 1) d, β⟩ₖ ∈ U)

lemma clause_definable (j c f : M) : ℒₛₑₜ-relation₃ (fun U x β => Clause j c f U x β) := by
  unfold Clause
  refine .or ?_ (.or ?_ ?_) <;> definability


theorem exists_isFix (j c f γ : M) : ∃ U : M, ∀ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ γ,
    ⟨x, β⟩ₖ ∈ U ↔ Clause j c f U x β := by
  have hd := clause_definable j c f
  obtain ⟨U, -, hU⟩ := exists_fixed (((ω : M) ^ (ω : M) : M) ×ˢ γ)
    (fun U p => ∃ x β, p = ⟨x, β⟩ₖ ∧ Clause j c f U x β)
    (by clear * - hd; definability) (by
      rintro S S' p hS ⟨x, β, rfl, h⟩
      refine ⟨x, β, rfl, ?_⟩
      rcases h with ⟨h, h' | h'⟩ | ⟨h, w, hw, h'⟩ | ⟨h, d, hd, hb, h'⟩
      · exact .inl ⟨h, .inl h'⟩
      · exact .inl ⟨h, .inr (hS _ h')⟩
      · exact .inr (.inl ⟨h, w, hw, hS _ h'⟩)
      · exact .inr (.inr ⟨h, d, hd, hb, hS _ h'⟩))
  refine ⟨U, fun x hx β hβ => (hU _ (kpair_mem_iff.2 ⟨hx, hβ⟩)).trans ⟨?_, fun h => ⟨x, β, rfl, h⟩⟩⟩
  rintro ⟨x', β', h, h'⟩
  obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
  exact h'

/-- The clauses, for arbitrary response functions `L₁` and `L₂`. -/
def IsFix (j f γ : M) (L₁ L₂ : M → M → M) (U : M) : Prop :=
  ∀ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U ↔
    (tag j x = 0 ∧ (β = f ‘ (nth j x 1) ∨ ⟨nth j x 2, β⟩ₖ ∈ U)) ∨
    (tag j x = 1 ∧ ∃ w ∈ (ω : M) ^ (ω : M), ⟨L₁ (nth j x 1) w, β⟩ₖ ∈ U) ∨
    (tag j x = 2 ∧ ∃ c ∈ (ω : M) ^ (ω : M), tag j c = 2 ∧ nth j c 1 = nth j x 1 ∧
      f ‘ (nth j c 2) ∈ f ‘ (nth j x 2) ∧ ⟨L₂ (nth j x 1) c, β⟩ₖ ∈ U)

set_option maxHeartbeats 1000000 in
/-- **Coding Lemma.** Let `f` map the reals onto `γ`, and let `U` be a fixed point of the clauses.
If the response functions satisfy determinacy in functional form, then every subset of every `δ < γ`
is coded by a real. -/
theorem coding_lemma {j f γ U : M} {L₁ L₂ : M → M → M} (hj : IsCoding j) (hγ : IsOrdinal γ)
    (hfs : ∀ β ∈ γ, ∃ x ∈ (ω : M) ^ (ω : M), f ‘ x = β) (hU : IsFix j f γ L₁ L₂ U)
    (hdet : ∀ P : M → M → Prop, (ℒₛₑₜ-relation P) →
      (∃ s ∈ (ω : M) ^ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M), P (L₁ s w) w) ∨
      ∃ t ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), ¬ P x (L₂ t x)) :
    ∀ δ ∈ γ, ∀ A ⊆ δ, ∃ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U ↔ β ∈ A := by
  suffices h : ∀ δ : Ordinal M, δ.val ∈ γ → ∀ A ⊆ δ.val, ∃ x ∈ (ω : M) ^ (ω : M),
      ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U ↔ β ∈ A from
    fun δ hδ => have := IsOrdinal.of_mem hδ; h (IsOrdinal.toOrdinal δ) hδ
  apply transfinite_induction (P := fun δ => δ ∈ γ → ∀ A ⊆ δ, ∃ x ∈ (ω : M) ^ (ω : M),
      ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U ↔ β ∈ A)
  · clear * -; definability
  intro δ ih hδγ A hA
  have hδ := δ.ordinal
  have ih' : ∀ β ∈ δ.val, ∀ A ⊆ β, ∃ x ∈ (ω : M) ^ (ω : M), ∀ ξ ∈ γ, ⟨x, ξ⟩ₖ ∈ U ↔ ξ ∈ A :=
    fun β hβ => ih ⟨β, IsOrdinal.of_mem hβ⟩ hβ (hγ.transitive _ hδγ _ hβ)
  by_cases hsucc : ∃ β ∈ δ.val, δ.val = succ β
  · obtain ⟨β, hβ, hδβ⟩ := hsucc
    by_cases hβA : β ∈ A
    · obtain ⟨b, hb, hbU⟩ := ih' β hβ (A ∩ β) (fun x hx => (mem_inter_iff.1 hx).2)
      obtain ⟨a, ha, haβ⟩ := hfs β (hγ.transitive _ hδγ _ hβ)
      obtain ⟨x, hx, h0, h1, h2⟩ := exists_tagged hj zero_mem_ω ha hb
      refine ⟨x, hx, fun ξ hξ => ?_⟩
      rw [hU x hx ξ hξ, h0, h1, h2, haβ, hbU ξ hξ]
      have h01 : (0 : M) ≠ 1 := zero_ne_one
      have h02 : (0 : M) ≠ 2 := two_ne_zero'.symm
      simp only [h01, h02, false_and, or_false, true_and, mem_inter_iff]
      constructor
      · rintro (rfl | h); exacts [hβA, h.1]
      · intro h
        rcases mem_succ_iff.1 (hδβ ▸ hA ξ h) with h' | h'
        · exact .inl h'
        · exact .inr ⟨h, h'⟩
    · refine ih' β hβ A fun ξ h => ?_
      rcases mem_succ_iff.1 (hδβ ▸ hA ξ h) with rfl | h'
      · exact absurd h hβA
      · exact h'
  · have hlim : ∀ β ∈ δ.val, succ β ∈ δ.val := fun β hβ => by
      have hβo : IsOrdinal β := IsOrdinal.of_mem hβ
      rcases IsOrdinal.mem_trichotomy (α := succ β) (β := δ.val) with h | h | h
      · exact h
      · exact absurd ⟨β, hβ, h.symm⟩ hsucc
      · rcases mem_succ_iff.1 h with h | h
        · exact absurd (h ▸ hβ) (mem_irrefl _)
        · exact absurd h (mem_asymm hβ)
    let Good : M → Prop := fun x => ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U → β ∈ A
    let Cov : M → M → Prop := fun x β => ∀ ξ ∈ A, ξ ∈ succ β → ⟨x, ξ⟩ₖ ∈ U
    have hGd : ℒₛₑₜ-predicate Good := by unfold Good; clear * -; definability
    have hCd : ℒₛₑₜ-relation Cov := by unfold Cov; clear * -; definability
    have hAγ : ∀ β ∈ A, β ∈ γ := fun β hβ => hγ.transitive _ hδγ _ (hA β hβ)
    rcases hdet (fun x₁ x₂ => Good x₁ ∧ (Good x₂ → ∀ β ∈ A, Cov x₂ β → Cov x₁ β))
      (by clear * - hGd hCd; definability) with ⟨s, hs, hwin⟩ | ⟨t, ht, hwin⟩
    · obtain ⟨x, hx, h0, h1, -⟩ := exists_tagged hj one_mem_ω hs hs
      refine ⟨x, hx, fun ξ hξ => ?_⟩
      rw [hU x hx ξ hξ, h0, h1]
      have h01 : (1 : M) ≠ 0 := one_ne_zero
      have h02 : (1 : M) ≠ 2 := two_ne_one'.symm
      simp only [h01, h02, false_and, or_false, false_or, true_and]
      constructor
      · rintro ⟨w, hw, h⟩; exact (hwin w hw).1 ξ hξ h
      · intro hξA
        obtain ⟨w, hw, hwU⟩ := ih' (succ ξ) (hlim ξ (hA ξ hξA)) (A ∩ succ ξ)
          (fun x hx => (mem_inter_iff.1 hx).2)
        refine ⟨w, hw, (hwin w hw).2 (fun β hβ h => (mem_inter_iff.1 ((hwU β hβ).1 h)).1) ξ hξA
          (fun β hβ hβξ => (hwU β (hAγ β hβ)).2 (mem_inter_iff.2 ⟨hβ, hβξ⟩)) ξ hξA
          (mem_succ_self ξ)⟩
    · have hwin' : ∀ x ∈ (ω : M) ^ (ω : M), Good x → Good (L₂ t x) ∧
          ∃ β ∈ A, Cov (L₂ t x) β ∧ ¬ Cov x β := fun x hx hg => by
        have := hwin x hx
        push Not at this
        exact this hg
      have key : ∀ ξ : Ordinal M, ∀ c ∈ (ω : M) ^ (ω : M), tag j c = 2 → nth j c 1 = t →
          f ‘ (nth j c 2) = ξ.val → Good c ∧ ∀ β ∈ A, β ∈ ξ.val → ⟨c, β⟩ₖ ∈ U := by
        apply transfinite_induction (P := fun ξ => ∀ c ∈ (ω : M) ^ (ω : M), tag j c = 2 →
          nth j c 1 = t → f ‘ (nth j c 2) = ξ → Good c ∧ ∀ β ∈ A, β ∈ ξ → ⟨c, β⟩ₖ ∈ U)
        · clear * - hGd; definability
        intro ξ ihξ c hc h2 ht' hfc
        have hmem : ∀ β ∈ γ, ⟨c, β⟩ₖ ∈ U ↔ ∃ c' ∈ (ω : M) ^ (ω : M), tag j c' = 2 ∧
            nth j c' 1 = t ∧ f ‘ (nth j c' 2) ∈ ξ.val ∧ ⟨L₂ t c', β⟩ₖ ∈ U := fun β hβ => by
          have h20 : (2 : M) ≠ 0 := two_ne_zero'
          have h21 : (2 : M) ≠ 1 := two_ne_one'
          rw [hU c hc β hβ, h2, ht', hfc]
          simp only [h20, h21, false_and, false_or, true_and]
        have ihc : ∀ c' ∈ (ω : M) ^ (ω : M), tag j c' = 2 → nth j c' 1 = t →
            f ‘ (nth j c' 2) ∈ ξ.val → Good c' ∧ ∀ β ∈ A, β ∈ f ‘ (nth j c' 2) → ⟨c', β⟩ₖ ∈ U :=
          fun c' hc' h h' hlt => ihξ ⟨_, IsOrdinal.of_mem hlt⟩ hlt c' hc' h h' rfl
        refine ⟨fun β hβ hcβ => ?_, fun β hβA hβξ => ?_⟩
        · obtain ⟨c', hc', h, h', hlt, hβU⟩ := (hmem β hβ).1 hcβ
          exact (hwin' c' hc' (ihc c' hc' h h' hlt).1).1 β hβ hβU
        · obtain ⟨y, hy, hyβ⟩ := hfs β (hAγ β hβA)
          obtain ⟨c', hc', h, h₁, h₂⟩ := exists_tagged hj two_mem_ω ht hy
          have hlt : f ‘ (nth j c' 2) ∈ ξ.val := by rwa [h₂, hyβ]
          obtain ⟨hg, hcov⟩ := ihc c' hc' h h₁ hlt
          obtain ⟨-, β₀, hβ₀, hC, hnC⟩ := hwin' c' hc' hg
          refine (hmem β (hAγ β hβA)).2 ⟨c', hc', h, h₁, hlt, hC β hβA ?_⟩
          simp only [Cov] at hnC
          push Not at hnC
          obtain ⟨ζ, hζA, hζ, hζU⟩ := hnC
          rw [h₂, hyβ] at hcov
          have hζo : IsOrdinal ζ := IsOrdinal.of_mem (hAγ ζ hζA)
          have hβo : IsOrdinal β := IsOrdinal.of_mem (hAγ β hβA)
          have hβ₀o : IsOrdinal β₀ := IsOrdinal.of_mem (hAγ β₀ hβ₀)
          rcases IsOrdinal.mem_trichotomy (α := ζ) (β := β) with h | rfl | h
          · exact absurd (hcov ζ hζA h) hζU
          · exact hζ
          · exact (hβ₀o.succ).transitive _ hζ _ h
      obtain ⟨y, hy, hyδ⟩ := hfs δ.val hδγ
      obtain ⟨c, hc, h, h₁, h₂⟩ := exists_tagged hj two_mem_ω ht hy
      obtain ⟨hg, hcov⟩ := key δ c hc h h₁ (by rw [h₂, hyδ])
      exact ⟨c, hc, fun β hβ => ⟨hg β hβ, fun hβA => hcov β hβA (hA β hβA)⟩⟩

end coding

/-! ### Ordinals below `Θ` -/

/-- `α < Θ`: the ordinal `α` is `0` or a surjective image of the set `R` of reals. -/
def BelowTheta (R α : M) : Prop := IsOrd α ∧ (IsEmp α ∨ ∃ g, IsSurj g R α)

section dictionary

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma isOrd_iff {α : M} : IsOrd α ↔ IsOrdinal α := by
  constructor
  · rintro ⟨htr, h⟩
    have key : ∀ x ∈ α, IsOrdinal x := by
      obtain ⟨S, hS⟩ := separation_exists α (fun x => ¬ IsOrdinal x) (by clear * -; definability)
      by_contra! hne
      obtain ⟨x₀, hx₀, hx₀'⟩ := hne
      have : IsNonempty S := ⟨x₀, (hS x₀).2 ⟨hx₀, hx₀'⟩⟩
      obtain ⟨x, hx, hmin⟩ := SetTheory.foundation S
      obtain ⟨hxα, hxo⟩ := (hS x).1 hx
      refine hxo (IsOrdinal.of_transitive_of_isOrdinal ⟨h x hxα⟩ fun y hy => ?_)
      by_contra hyo
      exact hmin y ((hS y).2 ⟨htr x hxα y hy, hyo⟩) hy
    exact IsOrdinal.of_transitive_of_isOrdinal ⟨htr⟩ key
  · intro h
    exact ⟨h.transitive, fun x hx => (IsOrdinal.of_mem hx).transitive⟩

lemma isSurj_iff {g X Y : M} : IsSurj g X Y ↔ g ∈ Y ^ X ∧ ∀ y ∈ Y, ∃ x ∈ X, g ‘ x = y := by
  unfold IsSurj
  rw [isFunc_iff]
  refine and_congr_right fun hg => forall₂_congr fun y _ => exists_congr fun x =>
    and_congr_right fun hx => ?_
  rw [app_iff]
  exact ⟨fun h => value_eq hg h, fun h => h ▸ kpair_value_mem hg hx⟩

/-- The Coding Lemma for a fixed point of the clauses. -/
lemma coding_lemma' (hM : M ⊨ ZF) (hAD : AD M) {j c f γ U : M} (hj : IsCoding j)
    (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (hγ : IsOrdinal γ)
    (hfs : ∀ β ∈ γ, ∃ x ∈ (ω : M) ^ (ω : M), f ‘ x = β)
    (hU : ∀ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U ↔ Clause j c f U x β) :
    ∀ δ ∈ γ, ∀ A ⊆ δ, ∃ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ γ, ⟨x, β⟩ₖ ∈ U ↔ β ∈ A := by
  refine coding_lemma (L₁ := LI c) (L₂ := LII c) hj hγ hfs (fun x hx β hβ => ?_) fun P hP => ?_
  · rw [hU x hx β hβ]
    simp only [Clause, Below, and_assoc]
  · rcases hAD.functional hM hc hci P hP with ⟨s, hs, h⟩ | ⟨t, ht, h⟩
    · exact .inl ⟨s, hs, fun w hw => (h w hw).2⟩
    · exact .inr ⟨t, ht, fun x hx => (h x hx).2⟩

end dictionary

/-! ### Part (3) of the localization lemma -/

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] lemma val_nth (j z n : Inner K) : (nth j z n).val = nth j.val z.val n.val := by simp [nth]
@[simp] lemma val_tag (j z : Inner K) : (tag j z).val = tag j.val z.val := by simp [tag]
@[simp] lemma val_two : (2 : Inner K).val = 2 := by rw [two_def, two_def]; simp


lemma below_iff' {j f x d : Inner K} : Below j f x d ↔ Below j.val f.val x.val d.val := by
  simp only [Below, ← val_inj, mem_iff, val_value', val_nth, val_tag, val_one, val_two]

/-- The clauses of the inductive definition are absolute. -/
lemma clause_iff (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {j c f U x β : Inner K} :
    Clause j c f U x β ↔ Clause j.val c.val f.val U.val x.val β.val := by
  unfold Clause
  rw [← val_reals hreal,
    ← exists_mem_iff (P := fun w => ⟨LI c.val (nth j.val x.val 1) w, β.val⟩ₖ ∈ U.val),
    ← exists_mem_iff (P := fun d => Below j.val f.val x.val d ∧
      ⟨LII c.val (nth j.val x.val 1) d, β.val⟩ₖ ∈ U.val)]
  simp only [← val_inj, kpair_mem_iff', val_value', val_nth, val_tag, val_LI, val_LII, val_zero,
    val_one, val_two, below_iff']

lemma injection_val (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {c : Inner K}
    (hc : c ∈ (ω : Inner K) ^ finSeq (ω : Inner K))
    (hci : ∀ s ∈ finSeq (ω : Inner K), ∀ t ∈ finSeq (ω : Inner K), c ‘ s = c ‘ t → s = t) :
    c.val ∈ (ω : M) ^ finSeq (ω : M) ∧
      ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c.val ‘ s = c.val ‘ t → s = t := by
  rw [← val_finSeq hreal]
  refine ⟨by simpa using mem_function_iff'.1 hc, fun s hs t ht h => ?_⟩
  obtain ⟨s, rfl⟩ := exists_val (mem_of_mem_val _ hs)
  obtain ⟨t, rfl⟩ := exists_val (mem_of_mem_val _ ht)
  exact congrArg val (hci s (mem_iff.2 hs) t (mem_iff.2 ht) (val_inj.1 (by simpa using h)))

/-- The core of part (3), for the Foundation library. -/
theorem exists_param (hM : M ⊨ ZF) (hAD : AD M) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)
    {α : Inner K} (hα : IsOrdinal α)
    (hg : ∃ g : Inner K, ∀ β ∈ α, ∃ x ∈ (ω : Inner K) ^ (ω : Inner K), g ‘ x = β) :
    ∃ U : Inner K, ∀ A : M, A ⊆ α.val →
      ∃ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ α.val, ⟨x, β⟩ₖ ∈ U.val ↔ β ∈ A := by
  classical
  obtain ⟨g, hg⟩ := hg
  obtain ⟨j, hj⟩ := exists_coding_seq (M := Inner K)
  obtain ⟨c, hc, hci⟩ := exists_injection (M := Inner K)
  -- a function `f` in `K` taking every value in `α + 1`
  obtain ⟨f, hf⟩ := replacement_exists ((ω : Inner K) ^ (ω : Inner K))
    (fun x => ⟨x, if tag j x = 0 then α else g ‘ (nth j x 1)⟩ₖ) (by
      have : ℒₛₑₜ-function₁ (fun x : Inner K => if tag j x = 0 then α else g ‘ (nth j x 1)) := by
        change ℒₛₑₜ-relation (fun y x : Inner K => y = if tag j x = 0 then α else g ‘ (nth j x 1))
        simp only [eq_ite_iff]
        clear * -; definability
      clear * - this; definability)
  have hfv : ∀ x ∈ (ω : Inner K) ^ (ω : Inner K),
      f ‘ x = if tag j x = 0 then α else g ‘ (nth j x 1) := fun x hx =>
    value_eq_of_unique ((hf _).2 ⟨x, hx, rfl⟩) fun y' hy' => by
      obtain ⟨x', -, h⟩ := (hf _).1 hy'
      obtain ⟨rfl, h⟩ := kpair_iff.1 h
      exact h
  have hfs : ∀ β ∈ succ α, ∃ x ∈ (ω : Inner K) ^ (ω : Inner K), f ‘ x = β := fun β hβ => by
    rcases mem_succ_iff.1 hβ with rfl | hβ
    · have hi := identity_mem_function (ω : Inner K)
      obtain ⟨x, hx, h, -, -⟩ := exists_tagged hj zero_mem_ω hi hi
      exact ⟨x, hx, by rw [hfv x hx, h]; simp⟩
    · obtain ⟨y, hy, rfl⟩ := hg β hβ
      obtain ⟨x, hx, h, h₁, -⟩ := exists_tagged hj one_mem_ω hy hy
      exact ⟨x, hx, by rw [hfv x hx, h, h₁]; simp⟩
  obtain ⟨U, hU⟩ := exists_isFix j c f (succ α)
  refine ⟨U, fun A hA => ?_⟩
  have hαo : IsOrdinal α.val := isOrdinal_val_iff.2 hα
  have hcv := injection_val hreal hc hci
  have hfs' : ∀ β ∈ succ α.val, ∃ x ∈ (ω : M) ^ (ω : M), f.val ‘ x = β := fun β hβ => by
    rw [← val_succ] at hβ
    obtain ⟨β, rfl⟩ := exists_val (mem_of_mem_val _ hβ)
    obtain ⟨x, hx, h⟩ := hfs β (mem_iff.2 hβ)
    exact ⟨x.val, val_reals hreal ▸ mem_iff.1 hx, by rw [← val_value', h]⟩
  have hU' : ∀ x ∈ (ω : M) ^ (ω : M), ∀ β ∈ succ α.val,
      ⟨x, β⟩ₖ ∈ U.val ↔ Clause j.val c.val f.val U.val x β := fun x hx β hβ => by
    rw [← val_succ] at hβ
    obtain ⟨β, rfl⟩ := exists_val (mem_of_mem_val _ hβ)
    obtain ⟨x, rfl⟩ := exists_val (hreal x hx)
    rw [← kpair_mem_iff', ← clause_iff hreal]
    exact hU x (mem_iff.2 (val_reals hreal ▸ hx)) β (mem_iff.2 hβ)
  obtain ⟨x, hx, h⟩ := coding_lemma' hM hAD (isCoding_val hj) hcv.1 hcv.2 hαo.succ hfs' hU' α.val
    (mem_succ_self _) A hA
  exact ⟨x, hx, fun β hβ => h β (mem_succ_iff.2 (.inr hβ))⟩

end Inner

/-- **Part (3) of the localization lemma.** Let `M` satisfy ZF + `AD`, and let `K` be a transitive
class that satisfies ZF and contains all reals of `M`. If `α < Θ` in `K`, then `K` contains every
subset of `α` that belongs to `M`, and `K` has a surjection from the reals onto the power set of
`α`. -/
theorem Inner.power_ordinal {K : Set M} [IsTransClass K] (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hreal : ∀ x R : M, IsReals R → x ε R → x ∈ K) (hAD : AD M) {R α : Inner K} (hR : IsReals R)
    (hα : BelowTheta R α) : (∀ A : M, Sub A α.val → A ∈ K) ∧
      ∃ P h : Inner K, (∀ x, x ε P ↔ Sub x α) ∧ IsSurj h R P := by
  have : Nonempty M := ⟨R.val⟩
  have := ToFoundation.models_ZF hM
  have : Nonempty (Inner K) := ⟨R⟩
  have := ToFoundation.models_ZF hKZF
  have hreal' : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K := fun x hx => hreal x _ (isReals_iff.2 rfl) hx
  obtain rfl := isReals_iff.1 hR
  obtain ⟨hαo, hα⟩ := hα
  have hg : ∃ g : Inner K, ∀ β ∈ α, ∃ x ∈ (ω : Inner K) ^ (ω : Inner K), g ‘ x = β := by
    rcases hα with hα | ⟨g, hg⟩
    · exact ⟨α, fun β hβ => absurd hβ (hα β)⟩
    · exact ⟨g, (isSurj_iff.1 hg).2⟩
  obtain ⟨U, hU⟩ := Inner.exists_param hM hAD hreal' (isOrd_iff.1 hαo) hg
  -- the subset of `α` coded by `x`
  have hdef : ℒₛₑₜ-function₁ (fun x : Inner K => {β ∈ α ; ⟨x, β⟩ₖ ∈ U}) := by
    have : ℒₛₑₜ-relation (fun y x : Inner K => ∀ β, β ∈ y ↔ β ∈ α ∧ ⟨x, β⟩ₖ ∈ U) := by
      clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), mem_sep_iff]
    exact Iff.rfl
  obtain ⟨h, hh, hhr⟩ := exists_graph (X := (ω : Inner K) ^ (ω : Inner K)) (Y := ℘ α) _ hdef
    fun x _ => mem_power_iff.2 (by simp)
  have hval : ∀ x ∈ (ω : Inner K) ^ (ω : Inner K), h ‘ x = {β ∈ α ; ⟨x, β⟩ₖ ∈ U} := fun x hx =>
    value_eq hh ((hhr _ _).2 ⟨hx, rfl⟩)
  have key : ∀ A : M, A ⊆ α.val → ∃ x ∈ (ω : Inner K) ^ (ω : Inner K), (h ‘ x).val = A :=
    fun A hA => by
      obtain ⟨x, hx, hxA⟩ := hU A hA
      have hx' : (⟨x, hreal' x hx⟩ : Inner K) ∈ (ω : Inner K) ^ (ω : Inner K) :=
        Inner.mem_iff.2 (Inner.val_reals hreal' ▸ hx)
      refine ⟨_, hx', ?_⟩
      rw [hval _ hx']
      refine Inner.val_eq_of (fun β => ?_) fun β hβ => α.mem_of_mem_val (hA β hβ)
      rw [mem_sep_iff, Inner.kpair_mem_iff', Inner.mem_iff]
      exact ⟨fun ⟨hβ, h⟩ => (hxA _ hβ).1 h, fun h => ⟨hA _ h, (hxA _ (hA _ h)).2 h⟩⟩
  refine ⟨fun A hA => ?_, ℘ α, h, fun x => mem_power_iff (V := Inner K),
    isSurj_iff.2 ⟨hh, fun A hA => ?_⟩⟩
  · obtain ⟨x, -, hx⟩ := key A hA
    exact hx ▸ (h ‘ x).property
  · obtain ⟨x, hx, h'⟩ := key A.val (Inner.subset_iff.1 (mem_power_iff.1 hA))
    exact ⟨x, hx, Inner.val_inj.1 h'⟩

/-- Part (3) of the localization lemma for `L(D, ℝ)`. -/
theorem LReal.power_ordinal (hM : M ⊨ ZF) (hAD : AD M) {D R : M} (hR : IsReals R)
    {R' α : LReal D R} (hR' : IsReals R') (hα : BelowTheta R' α) :
    (∀ A : M, Sub A α.val → InLReal D R A) ∧
      ∃ P h : LReal D R, (∀ x, x ε P ↔ Sub x α) ∧ IsSurj h R' P := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  refine Inner.power_ordinal hM (LReal.models_ZF hM D R) (fun x R'' hR'' hx => ?_) hAD hR' hα
  obtain rfl := isReals_iff.1 hR
  obtain rfl := isReals_iff.1 hR''
  exact (inLReal_right D _).of_mem hx

end ADPlus
