import ADPlus.DegreeSystem
import ADPlus.Cut
import ADPlus.InnerGames

/-!
# Countable sets closed under functions, and runs that enumerate them

* `exists_closure`: for a definable function `Φ : I × X^{<ω} → X`, `I` countable, and `a ∈ X` there
  is a countable subset of `X` that contains `a` and is closed under all `Φ(m, ·)`. No choice is
used.
* `exists_closed_run`: if a countable set `s` is closed under a strategy `S`, there is a run
  according to `S` whose set of moves is exactly `s`. The opponent enumerates `s`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `e` enumerates `s`. -/
def Enumerates (e s : M) : Prop := e ∈ s ^ (ω : M) ∧ ∀ v ∈ s, ∃ n ∈ (ω : M), e ‘ n = v

instance enumerates_definable : ℒₛₑₜ-relation[M] Enumerates := by unfold Enumerates; definability

lemma Enumerates.range_eq {e s : M} (h : Enumerates e s) : range e = s := by
  ext v
  rw [mem_range_iff]
  constructor
  · rintro ⟨n, hn⟩; exact (mem_of_mem_functions h.1 hn).2
  · intro hv
    obtain ⟨n, hn, rfl⟩ := h.2 v hv
    exact ⟨n, kpair_value_mem h.1 hn⟩

/-- A function on `ω` defined by course-of-values recursion, with values in `X`. -/
lemma exists_rec_function {X : M} (G : M → M) (hG : ℒₛₑₜ-function₁ G)
    (hX : ∀ t ∈ finSeq X, G t ∈ X) :
    ∃ p ∈ X ^ (ω : M), ∀ n ∈ (ω : M), p ‘ n = G (p ↾ n) := by
  obtain ⟨p, hp, hd, hv⟩ := exists_isRec G hG (α := (ω : M)) IsOrdinal.ω
  have key : ∀ n ∈ (ω : M), ∀ k ∈ n, p ‘ k ∈ X := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro k hk; exact absurd hk not_mem_empty
    · intro n hn ih k hk
      rcases mem_succ_iff.1 hk with rfl | hk
      · rw [hv k hn]
        refine hX _ (mem_finSeq_iff.2 ⟨k, hn, ?_⟩)
        have hp' : p ∈ range p ^ (ω : M) := hd ▸ hp.mem_function
        have hr := restrict_mem_function hp' hn
        refine mem_function_of_values (IsFunction.of_mem hr) (domain_eq_of_mem_function hr)
            fun i hi => ?_
        rw [value_restrict hp' hn hi]; exact ih i hi
      · exact ih k hk
  exact ⟨p, mem_function_of_values hp hd fun n hn => key _ (ω_succ_closed hn) n (by simp), hv⟩

/-- **Pigeonhole principle**: there is no injective function from `ω` to a natural number. -/
lemma not_injective_nat {n : M} (hn : n ∈ (ω : M)) : ∀ f ∈ n ^ (ω : M),
    ∃ i ∈ (ω : M), ∃ k ∈ (ω : M), i ≠ k ∧ f ‘ i = f ‘ k := by
  revert n
  apply naturalNumber_induction
  · definability
  · intro f hf; exact absurd (value_mem hf zero_mem_ω) not_mem_empty
  · intro n hn ih f hf
    by_contra! hcon
    -- skip the value `n`
    let g : M → M := fun k => the fun y => (f ‘ (succ k) ≠ n ∧ y = f ‘ (succ k))
        ∨ (f ‘ (succ k) = n ∧ y = f ‘ 0)
    have hgd : ℒₛₑₜ-function₁ g := by
      have hf : KElem (Set.univ : Set M) f := .of_mem trivial
      have hn : KElem (Set.univ : Set M) n := .of_mem trivial
      have h0 : KElem (Set.univ : Set M) (0 : M) := .of_mem trivial
      have : KFun (Set.univ : Set M) (fun v : Fin 1 → M => the fun y => (f ‘ (succ (v 0)) ≠ n ∧
          y = f ‘ (succ (v 0))) ∨ (f ‘ (succ (v 0)) = n ∧ y = f ‘ 0)) :=
        KFun.the (P := fun v y => (f ‘ (succ (v 0)) ≠ n ∧ y = f ‘ (succ (v 0))) ∨
          (f ‘ (succ (v 0)) = n ∧ y = f ‘ 0)) (by clear * - hf hn h0; kdefinability)
      exact KDef.definable this
    have hg₁ : ∀ k, f ‘ (succ k) ≠ n → g k = f ‘ (succ k) := fun k hk => the_eq (.inl ⟨hk, rfl⟩)
        fun y hy => by
      rcases hy with ⟨-, h⟩ | ⟨h, -⟩; exacts [h, absurd h hk]
    have hg₂ : ∀ k, f ‘ (succ k) = n → g k = f ‘ 0 := fun k hk => the_eq (.inr ⟨hk, rfl⟩)
        fun y hy => by
      rcases hy with ⟨h, -⟩ | ⟨-, h⟩; exacts [absurd hk h, h]
    have hfn : ∀ i ∈ (ω : M), f ‘ i ≠ n → f ‘ i ∈ n := fun i hi h' =>
      (mem_succ_iff.1 (value_mem hf hi)).resolve_left h'
    obtain ⟨F, hF, hFg⟩ := exists_graph (X := (ω : M)) (Y := n) g hgd fun k hk => by
      by_cases h' : f ‘ (succ k) = n
      · rw [hg₂ k h']
        exact hfn 0 zero_mem_ω fun h0 => hcon 0 zero_mem_ω (succ k) (ω_succ_closed hk)
          (fun h => succ_ne_zero k h.symm) (h0.trans h'.symm)
      · rw [hg₁ k h']; exact hfn _ (ω_succ_closed hk) h'
    have hFv : ∀ k ∈ (ω : M), F ‘ k = g k := fun k hk => value_eq hF ((hFg _ _).2 ⟨hk, rfl⟩)
    obtain ⟨i, hi, k, hk, hne, he⟩ := ih F hF
    rw [hFv i hi, hFv k hk] at he
    have hs : succ i ≠ succ k := fun h => hne (succ_inj.1 h)
    by_cases h₁ : f ‘ (succ i) = n <;> by_cases h₂ : f ‘ (succ k) = n
    · exact hcon _ (ω_succ_closed hi) _ (ω_succ_closed hk) hs (h₁.trans h₂.symm)
    · rw [hg₂ i h₁, hg₁ k h₂] at he
      exact hcon _ zero_mem_ω _ (ω_succ_closed hk) (fun h => succ_ne_zero k h.symm) he
    · rw [hg₁ i h₁, hg₂ k h₂] at he
      exact hcon _ (ω_succ_closed hi) _ zero_mem_ω (succ_ne_zero i) he
    · rw [hg₁ i h₁, hg₁ k h₂] at he
      exact hcon _ (ω_succ_closed hi) _ (ω_succ_closed hk) hs he

/-- An enumeration in which every element occurs above every natural number. -/
lemma exists_unbounded_enum {A : M} (hA : ∃ e : M, IsEnum e A) :
    ∃ E : M, ∀ a ∈ A, ∀ n ∈ (ω : M), ∃ N ∈ (ω : M), n ⊆ N ∧ E ‘ N = a := by
  obtain ⟨e, he⟩ := exists_isEnum_prod hA ⟨_, isEnum_omega⟩
  obtain ⟨κ, hκ, hκe⟩ := exists_code_of_enum he
  obtain ⟨E, hE⟩ := exists_graph' (ω : M) (fun N => kpair.π₁ (e ‘ N)) (by definability)
  refine ⟨E, fun a ha n hn => ?_⟩
  have hp : ∀ i ∈ (ω : M), (⟨a, i⟩ₖ : M) ∈ A ×ˢ (ω : M) := fun i hi => kpair_mem_iff.2 ⟨ha, hi⟩
  by_contra! hcon
  obtain ⟨F, hF, hFv⟩ := exists_graph (X := (ω : M)) (Y := n) (fun i => κ ‘ ⟨a, i⟩ₖ)
      (by definability)
    fun i hi => by
      have hN := value_mem hκ (hp i hi)
      rcases nat_subset_or hn hN with h | h
      · refine absurd ?_ (hcon _ hN h)
        rw [hE _ hN, hκe _ (hp i hi), kpair.π₁_kpair]
      · exact h
  obtain ⟨i, hi, k, hk, hne, he⟩ := not_injective_nat hn F hF
  rw [value_eq hF ((hFv _ _).2 ⟨hi, rfl⟩), value_eq hF ((hFv _ _).2 ⟨hk, rfl⟩)] at he
  have := congrArg (fun z => kpair.π₂ (e ‘ z)) he
  simp only [hκe _ (hp i hi), hκe _ (hp k hk), kpair.π₂_kpair] at this
  exact hne this

/-- The values of a function from a natural number to `ω` are bounded. -/
lemma exists_range_bound {n : M} (hn : n ∈ (ω : M)) : ∀ u ∈ (ω : M) ^ n, ∃ m ∈ (ω : M), ∀ i ∈ n,
    u ‘ i ∈ m := by
  revert n
  apply naturalNumber_induction
  · definability
  · intro u _; exact ⟨0, zero_mem_ω, fun i hi => absurd hi not_mem_empty⟩
  · intro n hn ih u hu
    have hsub : n ⊆ succ n := fun x hx => mem_succ_iff.2 (.inr hx)
    obtain ⟨m, hm, h⟩ := ih _ (restrict_mem_function' hu hsub)
    have hun : u ‘ n ∈ (ω : M) := value_mem hu (by simp)
    obtain ⟨l, hl, h₁, h₂⟩ := exists_nat_max hm (ω_succ_closed hun)
    refine ⟨l, hl, fun i hi => ?_⟩
    rcases mem_succ_iff.1 hi with rfl | hi
    · exact h₂ _ (by simp)
    · have := h i hi
      rw [value_restrict' hu hsub hi] at this
      exact h₁ _ this

/-- A finite sequence of values of `p ∈ X ^ ω` is a composition with a finite sequence of indices.
-/
lemma exists_indices {X p n t : M} (hp : p ∈ X ^ (ω : M)) (ht : t ∈ range p ^ n) :
    ∃ u ∈ (ω : M) ^ n, compose u p = t := by
  obtain ⟨u, hu⟩ := separation_exists (n ×ˢ (ω : M)) (fun z => p ‘ (kpair.π₂ z) = t ‘ (kpair.π₁ z) ∧
    ∀ l ∈ kpair.π₂ z, p ‘ l ≠ t ‘ (kpair.π₁ z)) (by definability)
  have hu' : ∀ i k, ⟨i, k⟩ₖ ∈ u ↔ (i ∈ n ∧ k ∈ (ω : M)) ∧ p ‘ k = t ‘ i ∧ ∀ l ∈ k, p ‘ l ≠ t ‘ i :=
      fun i k => by
    rw [hu]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have huf : u ∈ (ω : M) ^ n := by
    refine mem_function.intro (fun z hz => ((hu z).1 hz).1) fun i hi => ?_
    obtain ⟨k, hk⟩ := mem_range_iff.1 (value_mem ht hi)
    have hkω := (mem_of_mem_functions hp hk).1
    obtain ⟨k', ⟨-, h₁, h₂⟩, -⟩ := exists_least_ordinal (fun k => k ∈ (ω : M) ∧ p ‘ k = t ‘ i)
        (by definability)
      ⟨k, IsOrdinal.nat hkω, hkω, value_eq hp hk⟩
    refine ⟨k', (hu' _ _).2 ⟨⟨hi, h₁.1⟩, h₁.2, fun l hl he =>
        h₂ l hl ⟨IsTransitive.ω.transitive _ h₁.1 _ hl, he⟩⟩,
      fun y hy => ?_⟩
    obtain ⟨⟨-, hyω⟩, h₃, h₄⟩ := (hu' _ _).1 hy
    have := IsOrdinal.nat hyω
    have := IsOrdinal.nat h₁.1
    rcases IsOrdinal.mem_trichotomy (α := y) (β := k') with h | h | h
    · exact absurd ⟨hyω, h₃⟩ (h₂ y h)
    · exact h
    · exact absurd h₁.2 (h₄ _ h)
  refine ⟨u, huf, ?_⟩
  have htX : t ∈ X ^ n :=
    mem_function_of_mem_function_of_subset ht (range_subset_of_mem_function hp)
  have hc := compose_function huf hp
  refine fun_ext_value (IsFunction.of_mem hc) (IsFunction.of_mem ht)
    ((domain_eq_of_mem_function hc).trans (domain_eq_of_mem_function ht).symm) fun i hi => ?_
  rw [domain_eq_of_mem_function hc] at hi
  rw [value_compose huf hp hi]
  exact ((hu' _ _).1 (kpair_value_mem huf hi)).2.1

/-- A function defined by cases. -/
lemma ite_definable {P : M → Prop} {f g : M → M} (hP : ℒₛₑₜ-predicate P) (hf : ℒₛₑₜ-function₁ f)
    (hg : ℒₛₑₜ-function₁ g) [DecidablePred P] : ℒₛₑₜ-function₁ (fun t => if P t then f t else g t)
        := by
  have : ℒₛₑₜ-relation (fun y t : M => (P t ∧ y = f t) ∨ (¬ P t ∧ y = g t)) := by definability
  exact this.of_iff fun v => by simp only [eq_ite_iff]; exact Iff.rfl

/-- **Closure**: every element of `X` belongs to a countable subset of `X` that is closed under a
given definable family of functions of finitely many variables. -/
theorem exists_closure {X I a : M} (ha : a ∈ X) (hI : ∃ e : M, IsEnum e I) (Φ : M → M → M)
    (hΦ : ℒₛₑₜ-function₂ Φ) :
    ∃ s : M, s ⊆ X ∧ a ∈ s ∧ (∃ e, Enumerates e s) ∧ ∀ m ∈ I, ∀ t ∈ finSeq s, Φ m t ∈ X →
        Φ m t ∈ s := by
  classical
  obtain ⟨E, hE⟩ := exists_unbounded_enum (A := finSeq (ω : M) ×ˢ I)
    (exists_isEnum_prod exists_enumeration hI)
  -- step `N` applies the function to earlier terms; `E ‘ N` codes the indices
  let G : M → M := fun t => if (domain t ≠ 0 ∧ range (kpair.π₁ (E ‘ (domain t))) ⊆ domain t) ∧
      kpair.π₁ (E ‘ (domain t)) ∈ finSeq (ω : M) ∧
    (kpair.π₂ (E ‘ (domain t)) ∈ I ∧
    Φ (kpair.π₂ (E ‘ (domain t))) (compose (kpair.π₁ (E ‘ (domain t))) t) ∈ X)
        then Φ (kpair.π₂ (E ‘ (domain t))) (compose (kpair.π₁ (E ‘ (domain t))) t) else a
  have hGd : ℒₛₑₜ-function₁ G := by
    have h₁ : ℒₛₑₜ-function₁ (fun t : M => kpair.π₁ (E ‘ (domain t))) := by clear * -; definability
    have h₂ : ℒₛₑₜ-function₁ (fun t : M => kpair.π₂ (E ‘ (domain t))) := by clear * -; definability
    have h₃ : ℒₛₑₜ-function₁ (fun t : M => Φ (kpair.π₂ (E ‘ (domain t)))
        (compose (kpair.π₁ (E ‘ (domain t))) t)) := by
      clear * - hΦ; definability
    refine ite_definable ?_ h₃ (by definability)
    have h₄ : ∀ {f : M → M} (Y : M), (ℒₛₑₜ-function₁ f) → ℒₛₑₜ-predicate (fun t => f t ∈ Y) :=
        fun Y hf => by
      clear * - hf; definability
    have h₅ : ∀ {P Q : M → Prop}, (ℒₛₑₜ-predicate P) → (ℒₛₑₜ-predicate Q) →
        ℒₛₑₜ-predicate (fun t => P t ∧ Q t) :=
      fun hP hQ => .and hP hQ
    exact h₅ (by clear * -; definability) (h₅ (h₄ _ h₁) (h₅ (h₄ _ h₂) (h₄ _ h₃)))
  obtain ⟨p, hp, hv⟩ := exists_rec_function G hGd (X := X) fun t ht => by
    simp only [G]
    split_ifs with h
    · exact h.2.2.2
    · exact ha
  have hpr : p ∈ range p ^ (ω : M) := by
    have := IsFunction.of_mem hp
    have h' := this.mem_function
    rwa [domain_eq_of_mem_function hp] at h'
  have hrX : range p ⊆ X := range_subset_of_mem_function hp
  refine ⟨range p, hrX, ?_, ⟨p, hpr, fun v hv => ?_⟩, fun m hm t ht hXt => ?_⟩
  · refine mem_range_iff.2 ⟨0, ?_⟩
    have h0 : p ‘ 0 = a := by
      rw [hv 0 zero_mem_ω]
      have : domain (p ↾ (0 : M)) = 0 := domain_restrict_of_play hp zero_mem_ω
      simp only [G, this, ne_eq, not_true, false_and, ite_false]
    exact h0 ▸ kpair_value_mem hp zero_mem_ω
  · obtain ⟨n, hn⟩ := mem_range_iff.1 hv
    exact ⟨n, (mem_of_mem_functions hp hn).1, value_eq hp hn⟩
  · obtain ⟨n, hn, ht⟩ := mem_finSeq_iff.1 ht
    obtain ⟨u, hu, rfl⟩ := exists_indices hp ht
    obtain ⟨l, hl, hul⟩ := exists_range_bound hn u hu
    obtain ⟨N, hN, hlN, hEN⟩ := hE ⟨u, m⟩ₖ (kpair_mem_iff.2 ⟨mem_finSeq_iff.2 ⟨n, hn, hu⟩, hm⟩)
        _ (ω_succ_closed hl)
    have hdN : domain (p ↾ N) = N := domain_restrict_of_play hp hN
    have hlN' : ∀ i ∈ n, u ‘ i ∈ N := fun i hi => hlN _ (mem_succ_iff.2 (.inr (hul i hi)))
    have huN : range u ⊆ N := fun y hy => by
      obtain ⟨i, hi⟩ := mem_range_iff.1 hy
      rw [← value_eq hu hi]; exact hlN' i (mem_of_mem_functions hu hi).1
    have hu' : u ∈ N ^ n := mem_function_of_values (IsFunction.of_mem hu)
        (domain_eq_of_mem_function hu) hlN'
    have hpN : p ↾ N ∈ X ^ N := restrict_mem_function hp hN
    have hval : p ‘ N = Φ m (compose u p) := by
      rw [hv N hN]
      simp only [G, hdN, hEN, kpair.π₁_kpair, kpair.π₂_kpair]
      have hN0 : N ≠ 0 := fun h => by
        rw [h] at hlN; exact not_mem_empty (hlN l (by simp))
      have h₁ := compose_function hu' hpN
      have h₂ := compose_function hu hp
      have hcu : compose u (p ↾ N) = compose u p := by
        refine fun_ext_value (IsFunction.of_mem h₁) (IsFunction.of_mem h₂)
          ((domain_eq_of_mem_function h₁).trans (domain_eq_of_mem_function h₂).symm) fun i hi => ?_
        rw [domain_eq_of_mem_function h₁] at hi
        rw [value_compose hu' hpN hi, value_compose hu hp hi, value_restrict hp hN (hlN' i hi)]
      have hcond : (N ≠ 0 ∧ range u ⊆ N) ∧ u ∈ finSeq (ω : M) ∧ m ∈ I ∧ Φ m (compose u p) ∈ X :=
        ⟨⟨hN0, huN⟩, mem_finSeq_iff.2 ⟨n, hn, hu⟩, hm, hXt⟩
      simp only [hcu, hcond, and_self, ite_true, ne_eq, not_false_eq_true]
    exact mem_range_iff.2 ⟨N, hval ▸ kpair_value_mem hp hN⟩

/-- **Runs that enumerate a closed set.** Let `S` be a strategy on `X` and `s ⊆ X` a countable set
closed under `S`. For every division of the stages into `T` and its complement, where the complement
is enumerated by `d` with inverse `h`, there is a run in which the moves at stages in `T` follow `S`
and the other player enumerates `s` through `e`. -/
theorem exists_closed_run {S T e s h : M} (hSs : ∀ t ∈ finSeq s, S ‘ t ∈ s) (he : e ∈ s ^ (ω : M))
    (hh : h ∈ (ω : M) ^ (ω : M)) : ∃ p ∈ s ^ (ω : M), (∀ n ∈ (ω : M), n ∈ T → p ‘ n = S ‘ (p ↾ n)) ∧
      ∀ n ∈ (ω : M), n ∉ T → p ‘ n = e ‘ (h ‘ n) := by
  classical
  let G : M → M := fun t => if domain t ∈ (ω : M) ∧ domain t ∉ T then e ‘ (h ‘ (domain t))
      else S ‘ t
  have hGd : ℒₛₑₜ-function₁ G := by
    have : ℒₛₑₜ-relation (fun y t : M => ((domain t ∈ (ω : M) ∧ domain t ∉ T) ∧
        y = e ‘ (h ‘ (domain t))) ∨
        (¬ (domain t ∈ (ω : M) ∧ domain t ∉ T) ∧ y = S ‘ t)) := by clear * -; definability
    exact this.of_iff fun v => by simp only [G, eq_ite_iff]; exact Iff.rfl
  obtain ⟨p, hp, hv⟩ := exists_rec_function G hGd (X := s) fun t ht => by
    simp only [G]
    split_ifs with h'
    · exact value_mem he (value_mem hh h'.1)
    · exact hSs t ht
  refine ⟨p, hp, fun n hn hT => ?_, fun n hn hT => ?_⟩
  · rw [hv n hn]; simp only [G, domain_restrict_of_play hp hn, hn, hT, not_true, and_false,
      ite_false]
  · rw [hv n hn]; simp only [G, domain_restrict_of_play hp hn, hn, hT, not_false_eq_true, and_self,
      ite_true]

end ADPlus
