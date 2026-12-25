import ADPlus.GenericSequence

/-!
# Descending conditions

Let `s` be a finite or infinite sequence of sets and `t` a finite or infinite sequence of natural
numbers. Start with the index `t(0)`, and at stage `k + 1` pass to the index `t(k + 1)` if the set
`s(t(k + 1))` is contained in the current one; otherwise keep the current index. The set reached at
stage `k` is `cond s t k`. The recursion itself (`acc R t`) is defined for an arbitrary relation `R`
on `ω` in place of the inclusion of the sets `s(i)`.

The interface: `cond_mem`, `cond_ext` (extending `s` and `t` changes nothing), `cond_anti` (the sets
decrease), `cond_append` (every smaller set can be reached).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `a` is the sequence of current indices. -/
def IsAcc (R t a : M) : Prop := a ∈ (ω : M) ^ (ω : M) ∧ a ‘ 0 = t ‘ 0 ∧ ∀ k ∈ (ω : M),
  (⟨t ‘ (succ k), a ‘ k⟩ₖ ∈ R ∧ a ‘ (succ k) = t ‘ (succ k))
      ∨ (⟨t ‘ (succ k), a ‘ k⟩ₖ ∉ R ∧ a ‘ (succ k) = a ‘ k)

instance IsAcc.kdefinable {K : Set M} : KDef₃ K (IsAcc : M → M → M → Prop) :=
    by unfold IsAcc; kdefinability

noncomputable def acc (R t : M) : M := the (IsAcc R t)

instance acc.kdefinable {K : Set M} : KFun₂ K (acc : M → M → M) :=
  KFun.the (P := fun v a => IsAcc (v 0) (v 1) a) (by kdefinability)

instance acc.definable : ℒₛₑₜ-function₂[M] acc := KDef.definable (K := (∅ : Set M)) inferInstance

/-- Two sequences of indices agree as long as the data agree. -/
lemma IsAcc.congr {R R' t t' a a' n : M} (h : IsAcc R t a) (h' : IsAcc R' t' a')
    (ht : ∀ i ∈ n, t ‘ i = t' ‘ i)
    (hR : ∀ i ∈ n, ∀ i' ∈ n, (⟨t ‘ i, t ‘ i'⟩ₖ ∈ R ↔ ⟨t ‘ i, t ‘ i'⟩ₖ ∈ R')) :
    ∀ k ∈ (ω : M), succ k ⊆ n → a ‘ k = a' ‘ k ∧ ∃ i ∈ succ k, a ‘ k = t ‘ i := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro h0
    have h1 := h0 0 (by simp)
    exact ⟨by rw [h.2.1, h'.2.1, ht 0 h1], 0, by simp, h.2.1⟩
  · intro k hk ih hkn
    have hkn' : succ k ⊆ n := fun i hi => hkn i (mem_succ_iff.2 (.inr hi))
    obtain ⟨e, i, hi, hai⟩ := ih hkn'
    have hsk : succ k ∈ n := hkn _ (by simp)
    have hrel := hR _ hsk _ (hkn' i hi)
    rw [← hai] at hrel
    rcases h.2.2 k hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h'.2.2 k hk with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact ⟨by rw [h₂, h₄, ht _ hsk], succ k, by simp, h₂⟩
    · rw [← ht _ hsk, ← e] at h₃; exact absurd (hrel.1 h₁) h₃
    · rw [← ht _ hsk, ← e] at h₃; exact absurd (hrel.2 h₃) h₁
    · exact ⟨by rw [h₂, h₄, e], i, mem_succ_iff.2 (.inr hi), h₂.trans hai⟩

lemma acc_spec {R t : M} (ht : FinInf t) : IsAcc R t (acc R t) := by
  classical
  obtain ⟨a, ha, h0, hs⟩ := exists_natRec (X := (ω : M)) (a := t ‘ 0)
    (fun n z => if ⟨t ‘ (succ n), z⟩ₖ ∈ R then t ‘ (succ n) else z) (by
      have : ℒₛₑₜ-relation₃ (fun y n z : M => (⟨t ‘ (succ n), z⟩ₖ ∈ R ∧ y = t ‘ (succ n)) ∨
        (⟨t ‘ (succ n), z⟩ₖ ∉ R ∧ y = z)) := by clear * -; definability
      exact this.of_iff fun v => by simp only [eq_ite_iff]; exact Iff.rfl) (ht.spec zero_mem_ω).1
      fun n hn z hz => by split_ifs; exacts [(ht.spec (ω_succ_closed hn)).1, hz]
  have h : IsAcc R t a := ⟨ha, h0, fun k hk => by
    rw [hs k hk]; split_ifs with h'
    · exact .inl ⟨h', rfl⟩
    · exact .inr ⟨h', rfl⟩⟩
  have : acc R t = a := the_eq h fun b hb => play_ext hb.1 ha fun k hk =>
    (hb.congr h (n := (ω : M)) (fun _ _ => rfl) (fun _ _ _ _ => Iff.rfl) k hk
      (fun i hi => IsTransitive.ω.transitive _ (ω_succ_closed hk) _ hi)).1
  rw [this]; exact h

/-- The inclusion relation between the sets `s(i)`. -/
noncomputable def incl (s : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ; s ‘ (kpair.π₁ z) ⊆ s ‘ (kpair.π₂ z)}

lemma mem_incl_iff {s i k : M} : ⟨i, k⟩ₖ ∈ incl s ↔ (i ∈ (ω : M) ∧ k ∈ (ω : M)) ∧ s ‘ i ⊆ s ‘ k :=
    by simp [incl]

instance incl.kdefinable {K : Set M} : KFun₁ K (incl : M → M) := by
  have : KDef₂ K (fun a s : M => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧ s ‘ (kpair.π₁ z)
      ⊆ s ‘ (kpair.π₂ z)) := by
    kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), incl, mem_sep_iff]
  exact Iff.rfl

instance incl.definable : ℒₛₑₜ-function₁[M] incl := KDef.definable (K := (∅ : Set M)) inferInstance

/-- The set reached at stage `k`. -/
noncomputable def cond (s t k : M) : M := s ‘ ((acc (incl s) t) ‘ k)

instance cond.kdefinable {K : Set M} : KFun₃ K (cond : M → M → M → M) :=
    by unfold cond; kdefinability

instance cond.definable : ℒₛₑₜ-function₃[M] cond := KDef.definable (K := (∅ : Set M)) inferInstance

/-- `s ∈ Y ^ {<ω}`, `t ∈ ω ^ (k + 1)`, and the values of `t` are places of `s`. -/
def Valid (Y s t k : M) : Prop := s ∈ finSeq Y ∧ k ∈ (ω : M) ∧ t ∈ (ω : M) ^ succ k ∧ ∀ i ∈ succ k,
    t ‘ i ∈ domain s

instance Valid.kdefinable {K : Set M} : KDef₄ K (Valid : M → M → M → M → Prop) :=
    by unfold Valid; kdefinability

instance Valid.definable : ℒₛₑₜ-relation₄[M] Valid := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma value_of_sub {f g x : M} (hg : IsFunction g) (hf : IsFunction f) (hfg : f ⊆ g)
    (hx : x ∈ domain f) : g ‘ x = f ‘ x := by
  have h := kpair_value_mem hf.mem_function hx
  exact value_eq hg.mem_function (hfg _ h)

namespace Valid

variable {Y s t k : M} (h : Valid Y s t k)

include h

lemma finInf : FinInf t := .inl (mem_finSeq_iff.2 ⟨_, ω_succ_closed h.2.1, h.2.2.1⟩)

/-- **Extending the data changes nothing.** -/
lemma cond_ext {s' t' : M} (hs' : IsFunction s') (hs : s ⊆ s') (ht' : FinInf t')
    (hf : IsFunction t') (ht : t ⊆ t') :
    ∀ i ∈ succ k, cond s' t' i = cond s t i ∧ ∃ l ∈ succ k, cond s t i = s ‘ (t ‘ l) := by
  have hsf := IsFunction.of_mem (fs_dom h.1).2
  have htf := IsFunction.of_mem h.2.2.1
  have hdt := domain_eq_of_mem_function h.2.2.1
  have hv : ∀ i ∈ succ k, t ‘ i = t' ‘ i := fun i hi =>
      (value_of_sub hf htf ht (hdt.symm ▸ hi)).symm
  have hsv : ∀ i ∈ succ k, s' ‘ (t ‘ i) = s ‘ (t ‘ i) := fun i hi =>
      value_of_sub hs' hsf hs (h.2.2.2 i hi)
  intro i hi
  have hiω := IsTransitive.ω.transitive _ (ω_succ_closed h.2.1) _ hi
  have hsub : succ i ⊆ succ k := by
    have := IsOrdinal.nat (ω_succ_closed h.2.1)
    intro l hl
    rcases mem_succ_iff.1 hl with rfl | hl
    exacts [hi, this.transitive _ hi _ hl]
  obtain ⟨e, l, hl, hal⟩ := (acc_spec (R := incl s) h.finInf).congr (acc_spec (R := incl s') ht')
      (n := succ k) hv
    (fun i hi i' hi' => by
      rw [mem_incl_iff, mem_incl_iff, hsv i hi, hsv i' hi']) i hiω hsub
  refine ⟨?_, l, hsub l hl, by rw [cond, hal]⟩
  rw [cond, cond, ← e, hal, hsv l (hsub l hl)]

lemma cond_mem : cond s t k ∈ Y := by
  have hsf := IsFunction.of_mem (fs_dom h.1).2
  have htf := IsFunction.of_mem h.2.2.1
  obtain ⟨-, l, hl, hc⟩ := h.cond_ext hsf (subset_refl _) h.finInf htf (subset_refl _) k (by simp)
  rw [hc]; exact value_mem (fs_dom h.1).2 (h.2.2.2 l hl)

end Valid

/-- **The sets decrease.** -/
lemma cond_anti {s t : M} (ht : FinInf t) : ∀ l ∈ (ω : M), ∀ k ∈ succ l, cond s t l ⊆ cond s t k :=
    by
  have h := acc_spec (R := incl s) ht
  apply naturalNumber_induction
  · clear * -; definability
  · intro k hk
    rcases mem_succ_iff.1 hk with rfl | hk
    exacts [subset_refl _, absurd hk not_mem_empty]
  · intro l hl ih k hk
    rcases mem_succ_iff.1 hk with rfl | hk
    · exact subset_refl _
    · refine subset_trans ?_ (ih k hk)
      rcases h.2.2 l hl with ⟨h₁, h₂⟩ | ⟨-, h₂⟩
      · rw [cond, cond, h₂]; exact (mem_incl_iff.1 h₁).2
      · rw [cond, cond, h₂]

/-- **Every smaller set can be reached.** -/
lemma Valid.append {Y s t k i : M} (h : Valid Y s t k) (hi : i ∈ domain s)
    (hsub : s ‘ i ⊆ cond s t k) :
    Valid Y s (append t i) (succ k) ∧ cond s (append t i) (succ k) = s ‘ i := by
  have hiω : i ∈ (ω : M) := IsTransitive.ω.transitive _ (fs_dom h.1).1 _ hi
  have hsk := ω_succ_closed h.2.1
  have hsf := IsFunction.of_mem (fs_dom h.1).2
  have h₁ := append_mem_function h.2.2.1 hiω
  have hlast : (ADPlus.append t i) ‘ (succ k) = i := append_value h.2.2.1 hiω
  have hold : ∀ l ∈ succ k, (ADPlus.append t i) ‘ l = t ‘ l := fun l hl =>
    value_of_sub (IsFunction.of_mem h₁) (IsFunction.of_mem h.2.2.1) (append_sub t i)
      ((domain_eq_of_mem_function h.2.2.1).symm ▸ hl)
  have hv : Valid Y s (ADPlus.append t i) (succ k) := ⟨h.1, hsk, h₁, fun l hl => by
    rcases mem_succ_iff.1 hl with rfl | hl
    · rw [hlast]; exact hi
    · rw [hold l hl]; exact h.2.2.2 l hl⟩
  refine ⟨hv, ?_⟩
  have hc := (h.cond_ext hsf (subset_refl _) hv.finInf (IsFunction.of_mem h₁) (append_sub t i)
      k (by simp)).1
  rcases (acc_spec (R := incl s) hv.finInf).2.2 k h.2.1 with ⟨-, h₃⟩ | ⟨h₃, -⟩
  · rw [cond, h₃, hlast]
  · refine absurd (mem_incl_iff.2 ⟨⟨by rwa [hlast], value_mem (acc_spec hv.finInf).1 h.2.1⟩, ?_⟩) h₃
    rw [← hc] at hsub
    rwa [hlast]

end ADPlus
