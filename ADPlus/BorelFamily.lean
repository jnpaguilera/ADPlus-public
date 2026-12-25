import ADPlus.Contractions

/-!
# A wellordered union outside the class

If some `∞`-Borel set is outside a cut class `K`, then
some wellordered union of members of `K` is outside `K` (`IsCutClass.exists_family`). This is the
only place where `∞`-Borel codes are used for the cofinality of the cut. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- The section of a set of pairs: the set of reals at which the node `s` is true, if `V` is the
evaluation of a code (`IsEval`). -/
noncomputable def sec (V s : M) : M := {x ∈ (ω : M) ^ (ω : M) ; ⟨s, x⟩ₖ ∈ V}
lemma mem_sec_iff {V s x : M} : x ∈ sec V s ↔ x ∈ (ω : M) ^ (ω : M) ∧ ⟨s, x⟩ₖ ∈ V := by
  simp only [sec, mem_sep_iff]
instance sec_kdefinable {K : Set M} : KFun₂ K (sec : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun x V s : M => x ∈ (ω : M) ^ (ω : M) ∧ ⟨s, x⟩ₖ ∈ V := by kdefinability
  exact this.of_iff fun v => mem_sec_iff
instance sec_definable : ℒₛₑₜ-function₂[M] sec := KDef.definable (K := (∅ : Set M)) inferInstance

/-- The empty sequence is a node of every Boolean tree. -/
lemma root_mem {T l : M} (hBT : IsBoolTree T l) : (∅ : M) ∈ T := by
  obtain ⟨⟨⟨γ, w, hγ, hw, hTγ⟩, ⟨s₀, hs₀⟩, hTr⟩, -⟩ := id hBT
  obtain rfl := isOmega_iff.1 hw
  obtain ⟨n, hn, hs⟩ := hTγ s₀ hs₀
  have hs := isFunc_iff.1 hs
  rcases zero_or_succ n hn with rfl | ⟨m, -, rfl⟩
  · have : s₀ = ∅ := by
      ext z
      refine ⟨fun hz => ?_, fun hz => absurd hz not_mem_empty⟩
      obtain ⟨x, hx, -⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hs z hz)
      exact absurd (zero_def (V := M) ▸ hx) not_mem_empty
    exact this ▸ hs₀
  · have h0m : (0 : M) ∈ succ m := by
      have := IsOrdinal.nat (mem_iff_mem.1 hn)
      exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨m, mem_succ_self m⟩
    have := hTr s₀ (succ m) 0 (s₀ ↾ 0) hs₀
      (hasDom_iff.2 ⟨IsFunction.of_mem hs, domain_eq_of_mem_function hs⟩) h0m (isRestr_iff.2 rfl)
    rwa [zero_def, restrict_empty_eq] at this

/-- The root of a code evaluates to the coded set. -/
lemma sec_root (hM : M ⊨ ZF) {T l V B : M} (hBT : IsBoolTree T l) (hV : IsEval T l V)
    (hB : ∀ x, x ∈ B ↔ x ∈ (ω : M) ^ (ω : M) ∧ CodeTrue ⟨T, l⟩ₖ x) : sec V ∅ = B := by
  ext x
  rw [mem_sec_iff, hB]
  refine and_congr_right fun hx => ?_
  obtain ⟨E, hE, hEV⟩ := hV x hx
  rw [hEV]
  constructor
  · exact fun h => ⟨T, l, E, ∅, isOPair_iff.2 rfl, hE, isEmp_iff.2 rfl, h⟩
  · rintro ⟨T₁, l₁, E₁, z, hc₁, hE₁, hz, hzE⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 (isOPair_iff.1 hc₁)
    obtain rfl := isEmp_iff.1 hz
    exact hE₁.eq hM hBT hE ▸ hzE

lemma exists_eval_of_isInfBorel (hM : M ⊨ ZF) {B : M} (hB : IsInfBorel ((ω : M) ^ (ω : M)) B) :
    ∃ T l V : M, IsBoolTree T l ∧ IsEval T l V ∧ (∅ : M) ∈ T ∧ sec V ∅ = B := by
  obtain ⟨c, ⟨T, l, hc, hBT⟩, hcB⟩ := hB
  obtain rfl := isOPair_iff.1 hc
  obtain ⟨V, hV⟩ := exists_isEval hM hBT
  exact ⟨T, l, V, hBT, hV, root_mem hBT, sec_root hM hBT hV hcB⟩

/-- If some `∞`-Borel set of reals is not in `K`, then some union of an ordinal-indexed
family of sets in `K` is not in `K`. -/
theorem IsCutClass.exists_family (hK : IsCutClass K) (hM : M ⊨ ZF) {B : M}
    (hB : IsInfBorel ((ω : M) ^ (ω : M)) B) (hBK : B ∉ K) : ∃ κ C U : M, IsOrdinal κ ∧
      (∀ α ∈ κ, C ‘ α ⊆ (ω : M) ^ (ω : M) ∧ C ‘ α ∈ K) ∧ (∀ x, x ∈ U ↔ ∃ α ∈ κ, x ∈ C ‘ α) ∧
          U ∉ K := by
  classical
  obtain ⟨T, l, V, hBT, hV, h0, rfl⟩ := exists_eval_of_isInfBorel hM hB
  have hKd := hK.definable
  obtain ⟨S, hS⟩ := separation_exists T (fun s => ∃ A, A = sec V s ∧ A ∉ K)
    (by clear * - hKd; definability)
  obtain ⟨⟨⟨γ, w, hγ, hw, hTγ⟩, -, -⟩, hwf, ⟨Yl, hl⟩, hnode⟩ := id hBT
  obtain rfl := isOmega_iff.1 hw
  have hγo := isOrd_iff.1 hγ
  have hTf : T ⊆ finSeq γ := fun s hs => by
    obtain ⟨n, hn, h⟩ := hTγ s hs; exact mem_finSeq_iff.2 ⟨n, hn, isFunc_iff.1 h⟩
  -- a node outside `K` all of whose children are in `K`
  obtain ⟨s, hsS, hmin⟩ := child_wf hwf (S := S) (fun s hs => ((hS s).1 hs).1)
    ⟨∅, (hS _).2 ⟨h0, _, rfl, hBK⟩⟩
  obtain ⟨hsT, _, rfl, hsK⟩ := (hS s).1 hsS
  have hch : ∀ t, IsChild T s t → sec V t ∈ K := fun t ht => by
    by_contra h; exact hmin t ((hS t).2 ⟨(isChild_iff.1 ht).1, _, rfl, h⟩) ht
  obtain ⟨a, -, hsa⟩ := exists_of_mem_function (isFunc_iff.1 hl) s hsT
  -- the truth clause at `s`
  have htr : ∀ x ∈ (ω : M) ^ (ω : M),
      (∀ n ∈ (ω : M), ∀ m ∈ (ω : M), a = ⟨n, m⟩ₖ → (x ∈ sec V s ↔ ⟨n, m⟩ₖ ∈ x)) ∧
      (a = ∅ → (x ∈ sec V s ↔ ∃ t, IsChild T s t ∧ x ∉ sec V t)) ∧
      (a = succ ∅ → (x ∈ sec V s ↔ ∃ t, IsChild T s t ∧ x ∈ sec V t)) := fun x hx => by
    obtain ⟨E, hE, hEV⟩ := hV x hx
    have hsec : ∀ t, x ∈ sec V t ↔ t ∈ E := fun t => by rw [mem_sec_iff, and_iff_right hx, hEV]
    simp only [hsec]
    exact (isTruthSet_iff.1 hE).2 s hsT a hsa
  rcases hnode s a hsT (app_iff.2 hsa) with ⟨⟨n, m, hb⟩, -⟩ | ⟨hneg, t, ht, htu⟩ | hun
  · -- a leaf
    exfalso
    obtain ⟨hn, hm, ha⟩ := isBasicLabel_iff.1 hb
    refine hsK (hK.closed.mem_of_unique
      (P := fun A => ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ ⟨n, m⟩ₖ ∈ x) ?_ (fun x => ?_) fun A hA =>
          ?_)
    · have h₁ := hK.ord n (.nat hn)
      have h₂ := hK.ord m (.nat hm)
      clear * - h₁ h₂; kdefinability
    · exact ⟨fun h => ⟨(mem_sec_iff.1 h).1, ((htr x (mem_sec_iff.1 h).1).1 n hn m hm ha).1 h⟩,
        fun h => ((htr x h.1).1 n hn m hm ha).2 h.2⟩
    · ext x
      rw [hA]
      exact ⟨fun h => ((htr x h.1).1 n hn m hm ha).2 h.2,
        fun h => ⟨(mem_sec_iff.1 h).1, ((htr x (mem_sec_iff.1 h).1).1 n hn m hm ha).1 h⟩⟩
  · -- a complement
    exfalso
    have : sec V s = ((ω : M) ^ (ω : M)) \ sec V t := by
      ext x
      rw [mem_sdiff_iff]
      constructor
      · intro h
        have hx := (mem_sec_iff.1 h).1
        obtain ⟨t', ht', h'⟩ := ((htr x hx).2.1 (isNegLabel_iff.1 hneg)).1 h
        exact ⟨hx, htu t' ht' ▸ h'⟩
      · rintro ⟨hx, h⟩
        exact ((htr x hx).2.1 (isNegLabel_iff.1 hneg)).2 ⟨t, ht, h⟩
    exact hsK (this ▸ hK.compl_mem (hch t ht))
  · -- a union
    obtain ⟨hd, hsf⟩ := fs_dom (hTf s hsT)
    obtain ⟨C, hC⟩ := exists_graph' γ (fun y => if append s y ∈ T then sec V (append s y) else ∅)
        (by
      change ℒₛₑₜ-relation (fun z y : M => z = if append s y ∈ T then sec V (append s y) else ∅)
      simp only [eq_ite_iff]; clear * -; definability)
    have hchi : ∀ y ∈ γ, append s y ∈ T → IsChild T s (append s y) := fun y hy h =>
      (isChild_append_iff hsf hTf).2 ⟨h, y, hy, rfl⟩
    refine ⟨γ, C, sec V s, hγo, fun y hy => ?_, fun x => ?_, hsK⟩
    · rw [hC y hy]
      split_ifs with h
      · exact ⟨fun x hx => (mem_sec_iff.1 hx).1, hch _ (hchi y hy h)⟩
      · exact ⟨empty_subset _, hK.ord _ .empty⟩
    · constructor
      · intro h
        obtain ⟨t, ht, hxt⟩ := ((htr x (mem_sec_iff.1 h).1).2.2 (isUnionLabel_iff.1 hun)).1 h
        obtain ⟨htT, y, hy, rfl⟩ := (isChild_append_iff hsf hTf).1 ht
        exact ⟨y, hy, by rw [hC y hy, ite_eq_left htT]; exact hxt⟩
      · rintro ⟨y, hy, hxy⟩
        rw [hC y hy] at hxy
        split_ifs at hxy with h
        · exact ((htr x (mem_sec_iff.1 hxy).1).2.2 (isUnionLabel_iff.1 hun)).2 ⟨_, hchi y hy h, hxy⟩
        · exact absurd hxy not_mem_empty

/-! ### Sequences of sets in the class -/

/-- A sequence of sets of reals in `K` belongs to `K` if the ranks are bounded below the
cut. -/
theorem IsCut.seq_mem {ρ lam B β : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF)
    (hAD : AD M) (hDC : DCReal M) (hBf : IsFunction B) (hBd : domain B = ω)
    (hB : ∀ n ∈ (ω : M), B ‘ n ⊆ (ω : M) ^ (ω : M)) (hβ : β ∈ lam)
    (hr : ∀ n ∈ (ω : M), ρ ‘ (B ‘ n) ⊆ β) : B ∈ K := by
  classical
  obtain ⟨e, heK, he⟩ := hK.enum
  obtain ⟨j, hjK, hj⟩ := hK.coding
  obtain ⟨B₀, hB₀, rfl⟩ := h.attained
  obtain ⟨C, hC, rfl⟩ := h.rk.exists_eq hM hAD hDC hB₀ hβ
  have hCK := (h.mem_iff C hC).2 hβ
  let C' : M := ((ω : M) ^ (ω : M)) \ C
  -- `r` codes a tag and a continuous function
  obtain ⟨f, hf, hfs⟩ := hDC.exists_seq (fun n r => r ∈ (ω : M) ^ (ω : M) ∧
      ((tag j r = 0 ∧ B ‘ n = cpre e (nth j r 1) C)
          ∨ (tag j r = 1 ∧ B ‘ n = cpre e (nth j r 1) C')))
    (by clear * -; refine .and ?_ (.or (.and ?_ ?_) (.and ?_ ?_)) <;> definability)
    (fun n hn => by
      rcases h.rk.wle_or' hM hAD hDC (hB n hn) hC (hr n hn) with h' | h' <;>
        obtain ⟨r, hr, h'⟩ := h'.exists_cpre he
      · obtain ⟨x, hx, h₀, h₁, -⟩ := exists_tagged hj zero_mem_ω hr hr
        exact ⟨x, hx, .inl ⟨h₀, h₁ ▸ h'⟩⟩
      · obtain ⟨x, hx, h₀, h₁, -⟩ := exists_tagged hj one_mem_ω hr hr
        exact ⟨x, hx, .inr ⟨h₀, h₁ ▸ h'⟩⟩) fun _ _ h => h.1
  obtain ⟨z, hz, hzf⟩ := exists_code hj hf
  have hzK := hK.real z hz
  have hC'K : C' ∈ K := hK.compl_mem hCK
  refine hK.closed.mem_of_unique (P := fun B' => IsFunction B' ∧ domain B' = ω ∧ ∀ n ∈ (ω : M),
      ((tag j (nth j z n) = 0 ∧ B' ‘ n = cpre e (nth j (nth j z n) 1) C) ∨
        (tag j (nth j z n) = 1 ∧ B' ‘ n = cpre e (nth j (nth j z n) 1) C'))) ?_
    ⟨hBf, hBd, fun n hn => hzf n hn ▸ (hfs n hn).2⟩ fun B' ⟨h₁, h₂, h₃⟩ => ?_
  · generalize C' = C' at hC'K
    clear * - hzK hjK heK hCK hC'K
    refine .and ?_ (.and ?_ (.all (.imp ?_ (.or (.and ?_ ?_) (.and ?_ ?_))))) <;> kdefinability
  · refine fun_ext_value h₁ hBf (h₂.trans hBd.symm) fun n hn => ?_
    rw [h₂] at hn
    have h₄ := (hfs n hn).2
    rw [← hzf n hn] at h₄
    rcases h₃ n hn with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases h₄ with ⟨e₃, e₄⟩ | ⟨e₃, e₄⟩
    · rw [e₂, e₄]
    · exact absurd (e₁.symm.trans e₃) FFL.FirstOrder.SetTheory.one_ne_zero.symm
    · exact absurd (e₃.symm.trans e₁) FFL.FirstOrder.SetTheory.one_ne_zero.symm
    · rw [e₂, e₄]

end ADPlus
