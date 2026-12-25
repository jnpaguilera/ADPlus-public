import ADPlus.SuslinRelation
import ADPlus.LocalBorel

/-!
# The conditions belong to the class

For a cut class `K` the sets `{t : NodeCond u n t}` belong to `K` for every single `n`, although the
sequences `g` and `Z` in `u` need not belong to `K`: only finitely many terms of them are used
(`nodeCond_mem`). Together with the other conditions this gives the sequence of sets required by the
rank bound (`exists_form`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma LeastIndex.of_agree {g g' N k ξ η n : M} (hN : N ∈ (ω : M)) (hgg : ∀ i ∈ N, g ‘ i = g' ‘ i)
    (hk : k ∈ N)
    (hkξ : ξ ∈ succ (g ‘ k) ∧ η ∈ succ (g ‘ k)) (h : LeastIndex g ξ η n) : LeastIndex g' ξ η n := by
  have hNo := IsOrdinal.nat hN
  have hkω := IsTransitive.ω.transitive _ hN _ hk
  have := IsOrdinal.nat hkω
  have := IsOrdinal.nat h.1
  have hnN : n ∈ N := by
    rcases IsOrdinal.mem_trichotomy (α := n) (β := k) with h' | h' | h'
    · exact hNo.transitive _ hk _ h'
    · exact h' ▸ hk
    · exact absurd hkξ (h.2.2 k h')
  refine ⟨h.1, hgg n hnN ▸ h.2.1, fun m hm => ?_⟩
  rw [← hgg m (hNo.transitive _ hnN _ hm)]; exact h.2.2 m hm

lemma InCode.of_agree {j g g' Z Z' N k ξ η v : M} (hN : N ∈ (ω : M)) (hgg : ∀ i ∈ N, g ‘ i = g' ‘ i)
    (hZZ : ∀ i ∈ N, Z ‘ i = Z' ‘ i) (hk : k ∈ N) (hkξ : ξ ∈ succ (g ‘ k) ∧ η ∈ succ (g ‘ k))
    (h : InCode ⟨j, ⟨g, Z⟩ₖ⟩ₖ v ξ η) : InCode ⟨j, ⟨g', Z'⟩ₖ⟩ₖ v ξ η := by
  obtain ⟨n, hn, h'⟩ := h
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hn h'
  have hNo := IsOrdinal.nat hN
  have hkω := IsTransitive.ω.transitive _ hN _ hk
  have := IsOrdinal.nat hkω
  have := IsOrdinal.nat hn.1
  have hnN : n ∈ N := by
    rcases IsOrdinal.mem_trichotomy (α := n) (β := k) with h' | h' | h'
    · exact hNo.transitive _ hk _ h'
    · exact h' ▸ hk
    · exact absurd hkξ (hn.2.2 k h')
  refine ⟨n, ?_, ?_⟩
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hn.of_agree hN hgg hk hkξ
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair, ← hZZ n hnN] using h'

lemma ordOf_agree {j g g' Z Z' a : M} (h : Z ‘ ((nth j a 0) ‘ 0) = Z' ‘ ((nth j a 0) ‘ 0)) :
    ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ a = ordOf ⟨j, ⟨g', Z'⟩ₖ⟩ₖ a := by
  simp only [ordOf, kpair.π₁_kpair, kpair.π₂_kpair, h]

section
variable {K : Set M} {j p g Z lam : M} (hK : IsCutClass K) (hj : IsCoding j) (hjK : j ∈ K)
    (hZ : IsLevels j p g Z)
  (hlam : IsOrdinal lam) (hg : g ∈ lam ^ (ω : M)) (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n)
include hj hZ hlam hg hcof

omit hj hZ in
/-- A level that bounds two given levels. -/
lemma exists_common_level {m m' : M} (hm : m ∈ (ω : M)) (hm' : m' ∈ (ω : M)) : ∃ N ∈ (ω : M),
    m ∈ N ∧ m' ∈ N ∧ ∃ k ∈ N,
    ∀ ξ ∈ succ (g ‘ m), ∀ η ∈ succ (g ‘ m'), ξ ∈ succ (g ‘ k) ∧ η ∈ succ (g ‘ k) := by
  have h₁ : IsOrdinal (g ‘ m) := .of_mem (value_mem hg hm)
  have h₂ : IsOrdinal (g ‘ m') := .of_mem (value_mem hg hm')
  obtain ⟨β, hβ, h₃, h₄⟩ : ∃ β ∈ lam, g ‘ m ⊆ β ∧ g ‘ m' ⊆ β := by
    rcases IsOrdinal.subset_or_supset (g ‘ m) (g ‘ m') with h | h
    · exact ⟨_, value_mem hg hm', h, subset_refl _⟩
    · exact ⟨_, value_mem hg hm, subset_refl _, h⟩
  obtain ⟨k, hk, hβk⟩ := hcof β hβ
  have hβo : IsOrdinal β := .of_mem hβ
  have hko : IsOrdinal (g ‘ k) := .of_mem (value_mem hg hk)
  have key : ∀ α : M, IsOrdinal α → α ⊆ β → ∀ ξ ∈ succ α, ξ ∈ succ (g ‘ k) := fun α hα hαβ ξ hξ =>
      by
    refine mem_succ_iff.2 (.inr ?_)
    rcases mem_succ_iff.1 hξ with rfl | hξ
    · rcases IsOrdinal.subset_iff.1 hαβ with h | h
      · rw [h]; exact hβk
      · exact hko.transitive _ hβk _ h
    · exact hko.transitive _ hβk _ (hαβ ξ hξ)
  obtain ⟨N₁, hN₁, h₅, h₆⟩ := exists_nat_max (ω_succ_closed hm) (ω_succ_closed hm')
  obtain ⟨N, hN, h₇, h₈⟩ := exists_nat_max hN₁ (ω_succ_closed hk)
  exact ⟨N, hN, h₇ _ (h₅ _ (by simp)), h₇ _ (h₆ _ (by simp)), k, h₈ _ (by simp), fun ξ hξ η hη =>
    ⟨key _ h₁ h₃ ξ hξ, key _ h₂ h₄ η hη⟩⟩

omit hlam hg hcof in
lemma ordOf_mem {a : M} (ha : a ∈ (ω : M) ^ (ω : M)) :
    ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ a ∈ succ (g ‘ ((nth j a 0) ‘ 0)) := by
  have h₀ := value_mem ((ContFn.nth hj zero_mem_ω).mem a ha) zero_mem_ω
  simp only [ordOf, kpair.π₁_kpair, kpair.π₂_kpair]
  exact value_mem (hZ _ h₀).2.1.1 ((ContFn.nth hj one_mem_ω).mem a ha)

omit hlam hg hcof in
/-- For given levels only finitely many terms of the sequences matter. -/
lemma nodeCond_agree {n t m m' N g' Z' : M} (ht : t ∈ (ω : M) ^ (ω : M)) (hm : m ∈ (ω : M))
    (hm' : m' ∈ (ω : M))
    (hn : n = jp j m m') (hN : N ∈ (ω : M)) (hmN : m ∈ N) (hm'N : m' ∈ N) {k : M} (hk : k ∈ N)
    (hkb : ∀ ξ ∈ succ (g ‘ m), ∀ η ∈ succ (g ‘ m'), ξ ∈ succ (g ‘ k) ∧ η ∈ succ (g ‘ k))
    (hgg : ∀ i ∈ N, g ‘ i = g' ‘ i) (hZZ : ∀ i ∈ N, Z ‘ i = Z' ‘ i) :
    NodeCond ⟨j, ⟨g, Z⟩ₖ⟩ₖ n t ↔ NodeCond ⟨j, ⟨g', Z'⟩ₖ⟩ₖ n t := by
  have hnth : ∀ n ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), nth j x n ∈ (ω : M) ^ (ω : M) :=
      fun n hn x hx =>
    (ContFn.nth hj hn).mem x hx
  have h1 : (1 : M) ∈ (ω : M) := one_mem_ω
  have ht₀ := hnth 0 zero_mem_ω t ht
  have hy : ty j t ∈ (ω : M) ^ (ω : M) := hnth 0 zero_mem_ω _ ht₀
  have hx : tx j t ∈ (ω : M) ^ (ω : M) := hnth 1 h1 _ ht₀
  have hy₁ := hnth 1 h1 _ hy
  have hx₁ := hnth 1 h1 _ hx
  have htag : ∀ x ∈ (ω : M) ^ (ω : M), tagOf j x ∈ (ω : M) := fun x hx =>
    value_mem (hnth 0 zero_mem_ω _ (hnth 1 h1 x hx)) zero_mem_ω
  simp only [NodeCond, kpair.π₁_kpair]
  refine imp_congr_right fun he => ?_
  obtain ⟨e₁, e₂⟩ := jp_inj hj (htag _ hy) hm (htag _ hx) hm' (he.trans hn)
  rw [tagOf] at e₁ e₂
  have h₁ := ordOf_mem hj hZ hy₁
  have h₂ := ordOf_mem hj hZ hx₁
  rw [e₁] at h₁; rw [e₂] at h₂
  have hb := hkb _ h₁ _ h₂
  rw [← ordOf_agree (g := g) (g' := g') (Z := Z) (Z' := Z') (a := nth j (ty j t) 1)
      (by rw [e₁]; exact hZZ m hmN),
    ← ordOf_agree (g := g) (g' := g') (Z := Z) (Z' := Z') (a := nth j (tx j t) 1)
        (by rw [e₂]; exact hZZ m' hm'N)]
  exact ⟨fun h => h.of_agree hN hgg hZZ hk hb, fun h => h.of_agree hN (fun i hi => (hgg i hi).symm)
    (fun i hi => (hZZ i hi).symm) hk (by rwa [← hgg k hk])⟩

include hK hjK

/-- **The node conditions belong to the class.** -/
theorem nodeCond_mem (hZf : ∃ Y : M, Z ∈ Y ^ (ω : M) ∧ ∀ y ∈ Y, y ∈ K) {n : M} (hn : n ∈ (ω : M))
    {A : M}
    (hA : ∀ t, t ∈ A ↔ t ∈ (ω : M) ^ (ω : M) ∧ NodeCond ⟨j, ⟨g, Z⟩ₖ⟩ₖ n t) : A ∈ K := by
  have hKd := hK.definable
  by_cases hex : ∃ m ∈ (ω : M), ∃ m' ∈ (ω : M), n = jp j m m'
  · obtain ⟨m, hm, m', hm', hnm⟩ := hex
    obtain ⟨N, hN, hmN, hm'N, k, hk, hkb⟩ := exists_common_level hlam hg hcof hm hm'
    obtain ⟨Y, hZY, hYK⟩ := hZf
    have hgN : g ↾ N ∈ K := hK.closed.finSeq_mem hKd (fun α hα => hK.ord α (.of_mem hα))
        _ (restrict_mem_finSeq hg hN)
    have hZN : Z ↾ N ∈ K := hK.closed.finSeq_mem hKd hYK _ (restrict_mem_finSeq hZY hN)
    have hu : (⟨j, ⟨g ↾ N, Z ↾ N⟩ₖ⟩ₖ : M) ∈ K :=
        hK.closed.kpair_mem hjK (hK.closed.kpair_mem hgN hZN)
    obtain ⟨B, hBK, hB⟩ := hK.closed.sep_mem (P := NodeCond ⟨j, ⟨g ↾ N, Z ↾ N⟩ₖ⟩ₖ n) (by
      have h₁ : KElem K (⟨j, ⟨g ↾ N, Z ↾ N⟩ₖ⟩ₖ : M) := .of_mem hu
      have h₂ : KElem K n := .of_mem (hK.ord n (.nat hn))
      generalize (⟨j, ⟨g ↾ N, Z ↾ N⟩ₖ⟩ₖ : M) = u at h₁ ⊢
      clear * - h₁ h₂; kdefinability) hK.reals_mem
    have : A = B := by
      ext t
      rw [hA, hB]
      refine and_congr_right fun ht => ?_
      exact nodeCond_agree hj hZ ht hm hm' hnm hN hmN hm'N hk hkb
        (fun i hi => (value_restrict hg hN hi).symm) fun i hi => (value_restrict hZY hN hi).symm
    rw [this]; exact hBK
  · have : A = (ω : M) ^ (ω : M) := by
      ext t
      rw [hA]
      refine ⟨fun h => h.1, fun ht => ⟨ht, fun he => absurd ?_ hex⟩⟩
      have hnth : ∀ n ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), nth j x n ∈ (ω : M) ^ (ω : M) :=
          fun n hn x hx =>
        (ContFn.nth hj hn).mem x hx
      have h1 : (1 : M) ∈ (ω : M) := one_mem_ω
      have ht₀ := hnth 0 zero_mem_ω t ht
      have htag : ∀ x ∈ (ω : M) ^ (ω : M), tagOf j x ∈ (ω : M) := fun x hx =>
        value_mem (hnth 0 zero_mem_ω _ (hnth 1 h1 x hx)) zero_mem_ω
      simp only [kpair.π₁_kpair] at he
      exact ⟨_, htag _ (hnth 0 zero_mem_ω _ ht₀), _, htag _ (hnth 1 h1 _ ht₀), he.symm⟩
    rw [this]; exact hK.reals_mem

end

section
variable {K : Set M} {j c s C H Γ : M} (hK : IsCutClass K) (hj : IsCoding j) (hjK : j ∈ K)
    (hcK : c ∈ K) (hsK : s ∈ K)
  (hCK : C ∈ K) {E : M → M → M} (hE : KFun₂ K E)
include hK hjK hcK hsK

include hCK hE in
lemma exists_fixSet : ∃ A ∈ K, ∀ t, t ∈ A ↔ t ∈ (ω : M) ^ (ω : M) ∧ FixCond j c s C E t := by
  have h₁ : KElem K j := .of_mem hjK
  have h₂ : KElem K c := .of_mem hcK
  have h₃ : KElem K s := .of_mem hsK
  have h₄ : KElem K C := .of_mem hCK
  have h1 := one_kelem (K := K)
  have hx : KFun₁ K (fun t : M => nth j (tx j t) 0) := by clear * - h₁; kdefinability
  have hy : KFun₁ K (fun t : M => nth j (ty j t) 0) := by clear * - h₁; kdefinability
  have hL : KFun₁ K (fun t : M => nth j (LI c s (nth j (tx j t) 0)) 1) := by
    have : KFun₃ K (LI : M → M → M → M) := by
      have : KDef₄ K (fun a c s w : M => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ n,
          p = ⟨n, s ‘ (c ‘ (w ↾ n))⟩ₖ) := by
        kdefinability
      refine KDef.of_iff (Q := _) this fun v => ?_
      simp only [mem_ext_iff (x := v 0), LI, mem_sep_iff]
      exact Iff.rfl
    clear * - h₁ h₂ h₃ h1 hx this; kdefinability
  have hR : KFun₁ K (fun t : M => E (th j t) (tz j t)) := by clear * - h₁ hE; kdefinability
  have hz : KDef₁ K (fun t : M => tz j t ∈ C) := by clear * - h₁ h₄; kdefinability
  refine hK.closed.sep_mem (P := FixCond j c s C E) ?_ hK.reals_mem
  unfold FixCond
  refine .and ?_ (.and hz ?_)
  · clear * - hx hy; kdefinability
  · clear * - hL hR; kdefinability

lemma graphCond_mem {n : M} (hΓ : Γ ‘ n ∈ K) {A : M}
    (hA : ∀ t, t ∈ A ↔ t ∈ (ω : M) ^ (ω : M) ∧ GraphCond j c s Γ n t) :
    A ∈ K := by
  have h₁ : KElem K j := .of_mem hjK
  have h₂ : KElem K c := .of_mem hcK
  have h₃ : KElem K s := .of_mem hsK
  have h₄ : KElem K (Γ ‘ n) := .of_mem hΓ
  have hx : KFun₁ K (fun t : M => nth j (tx j t) 0) := by
    have h1 := one_kelem (K := K)
    clear * - h₁ h1; kdefinability
  have hL : KFun₁ K (fun t : M => nth j (LI c s (nth j (tx j t) 0)) 0) := by
    have : KFun₃ K (LI : M → M → M → M) := by
      have : KDef₄ K (fun a c s w : M => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ n,
          p = ⟨n, s ‘ (c ‘ (w ↾ n))⟩ₖ) := by
        kdefinability
      refine KDef.of_iff (Q := _) this fun v => ?_
      simp only [mem_ext_iff (x := v 0), LI, mem_sep_iff]
      exact Iff.rfl
    clear * - h₁ h₂ h₃ hx this; kdefinability
  have hG : KFun₁ K (fun t : M => rpair j (rpair j (nth j (LI c s (nth j (tx j t) 0)) 0) (th j t))
      (ta j t)) := by
    clear * - h₁ hL; kdefinability
  obtain ⟨B, hB, hBt⟩ := hK.closed.sep_mem (P := GraphCond j c s Γ n) (by
    unfold GraphCond
    generalize Γ ‘ n = D at h₄ ⊢
    clear * - hG h₄; kdefinability) hK.reals_mem
  have : A = B := by ext t; rw [hA, hBt]
  rw [this]; exact hB

end

lemma graphCond_definable (j c s Γ : M) : ℒₛₑₜ-relation (GraphCond j c s Γ) :=
    by unfold GraphCond; definability

/-- **The step relation has the form required by the rank bound.** -/
theorem exists_form {K : Set M} {j p g Z lam c s C H Γ : M} (hK : IsCutClass K) (hj : IsCoding j)
    (hjK : j ∈ K)
    (hZ : IsLevels j p g Z) (hlam : IsOrdinal lam) (hg : g ∈ lam ^ (ω : M))
        (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n)
    (hZf : ∃ Y : M, Z ∈ Y ^ (ω : M) ∧ ∀ y ∈ Y, y ∈ K) (hcK : c ∈ K) (hsK : s ∈ K) (hCK : C ∈ K)
    (hCR : C ⊆ (ω : M) ^ (ω : M)) {E : M → M → M} (hE : KFun₂ K E) (hΓ : ∀ n ∈ (ω : M), Γ ‘ n ∈ K)
    (hH : ∀ u ∈ (ω : M) ^ (ω : M), H ‘ u ∈ (ω : M) ^ (ω : M))
    (hgraph : ∀ u ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), y = H ‘ u ↔ ∃ a ∈ (ω : M)
        ^ (ω : M), ∀ n ∈ (ω : M),
      rpair j (rpair j u y) a ∈ Γ ‘ n)
    (hLI : ∀ w ∈ (ω : M) ^ (ω : M), LI c s w ∈ (ω : M) ^ (ω : M))
    (hWF : ∀ w ∈ (ω : M) ^ (ω : M), ¬ Ill ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam w ↔ ∃ z ∈ C, nth j (LI c s w)
        1 = E (H ‘ (nth j (LI c s w) 0)) z) :
    ∃ Hs : M, (∀ n ∈ (ω : M), Hs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Hs ‘ n ∈ K) ∧ ∀ y ∈ (ω : M) ^ (ω : M),
        ∀ x ∈ (ω : M) ^ (ω : M),
      (Step ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam y x ↔ ∃ z ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), rpair j (rpair j y x)
          z ∈ Hs ‘ n) := by
  have hgd := graphCond_definable j c s Γ
  obtain ⟨A₀, hA₀K, hA₀⟩ := exists_fixSet hK hjK hcK hsK hCK hE
  obtain ⟨Z₁, hZ₁⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M))) (fun z => kpair.π₂ z ∈ A₀ ∧
    GraphCond j c s Γ (kpair.π₁ z) (kpair.π₂ z) ∧ NodeCond ⟨j, ⟨g, Z⟩ₖ⟩ₖ (kpair.π₁ z) (kpair.π₂ z))
    (by clear * - hgd; definability)
  obtain ⟨Hs, hHs⟩ := exists_graph' (ω : M) (fun n => fiber ((ω : M) ^ (ω : M)) Z₁ n)
      (by clear * -; definability)
  have hmem : ∀ n ∈ (ω : M), ∀ t, t ∈ Hs ‘ n ↔ t ∈ (ω : M) ^ (ω : M) ∧ FixCond j c s C E t ∧
      GraphCond j c s Γ n t ∧
      NodeCond ⟨j, ⟨g, Z⟩ₖ⟩ₖ n t := fun n hn t => by
    rw [hHs n hn, mem_fiber_iff, hZ₁, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, hA₀]
    exact ⟨fun ⟨h₁, _, ⟨_, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ =>
        ⟨h₁, ⟨hn, h₁⟩, ⟨h₁, h₂⟩, h₃⟩⟩
  refine ⟨Hs, fun n hn => ⟨fun t ht => ((hmem n hn t).1 ht).1, ?_⟩, fun y hy x hx => ?_⟩
  · obtain ⟨A₁, hA₁⟩ := separation_exists ((ω : M) ^ (ω : M)) (GraphCond j c s Γ n)
      (by clear * - hgd; definability)
    obtain ⟨A₂, hA₂⟩ := separation_exists ((ω : M) ^ (ω : M)) (NodeCond ⟨j, ⟨g, Z⟩ₖ⟩ₖ n)
        (by clear * -; definability)
    have h₁ := graphCond_mem hK hjK hcK hsK (hΓ n hn) hA₁
    have h₂ := nodeCond_mem hK hj hjK hZ hlam hg hcof hZf hn hA₂
    have : Hs ‘ n = A₀ ∩ (A₁ ∩ A₂) := by
      ext t
      rw [hmem n hn, mem_inter_iff, mem_inter_iff, hA₀, hA₁, hA₂]
      exact ⟨fun ⟨h, h₁, h₂, h₃⟩ => ⟨⟨h, h₁⟩, ⟨h, h₂⟩, h, h₃⟩, fun ⟨⟨h, h₁⟩, ⟨_, h₂⟩, _, h₃⟩ =>
          ⟨h, h₁, h₂, h₃⟩⟩
    rw [this]; exact hK.closed.inter_mem hA₀K (hK.closed.inter_mem h₁ h₂)
  · have h1 : (1 : M) ∈ (ω : M) := one_mem_ω
    have hnth : ∀ n ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), nth j x n ∈ (ω : M) ^ (ω : M) :=
        fun n hn x hx =>
      (ContFn.nth hj hn).mem x hx
    have hyx := rpair_mem hj hy hx
    have hw := hnth 0 zero_mem_ω x hx
    have hu := hnth 0 zero_mem_ω _ (hLI _ hw)
    have hty : ∀ z ∈ (ω : M) ^ (ω : M), ty j (rpair j (rpair j y x) z) = y := fun z hz => by
      rw [ty, nth_rpair₀ hj hyx hz, nth_rpair₀ hj hy hx]
    have htx : ∀ z ∈ (ω : M) ^ (ω : M), tx j (rpair j (rpair j y x) z) = x := fun z hz => by
      rw [tx, nth_rpair₀ hj hyx hz, nth_rpair₁ hj hy hx]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      simp only [kpair.π₁_kpair] at h₁ h₂ h₃
      obtain ⟨z, hz, hze⟩ := (hWF _ hw).1 h₂
      obtain ⟨a, ha, haΓ⟩ := (hgraph _ hu _ (hH _ hu)).1 rfl
      have hz' := hCR z hz
      have hHa := rpair_mem hj (hH _ hu) ha
      have hzz := rpair_mem hj hz' hHa
      refine ⟨_, hzz, fun n hn => (hmem n hn _).2 ⟨rpair_mem hj hyx hzz, ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · rw [hty _ hzz, htx _ hzz, h₁]
      · rw [tz, nth_rpair₁ hj hyx hzz, nth_rpair₀ hj hz' hHa]; exact hz
      · rw [htx _ hzz, th, tz, nth_rpair₁ hj hyx hzz, nth_rpair₀ hj hz' hHa, nth_rpair₁ hj hz' hHa,
          nth_rpair₀ hj (hH _ hu) ha]
        exact hze
      · rw [GraphCond, htx _ hzz, th, ta, nth_rpair₁ hj hyx hzz, nth_rpair₁ hj hz' hHa,
          nth_rpair₀ hj (hH _ hu) ha,
          nth_rpair₁ hj (hH _ hu) ha]
        exact haΓ n hn
      · intro _
        simp only [kpair.π₁_kpair]
        rw [hty _ hzz, htx _ hzz]; exact h₃
    · rintro ⟨z, hz, hzH⟩
      obtain ⟨ht, ⟨h₁, h₂, h₃⟩, -, -⟩ := (hmem 0 zero_mem_ω _).1 (hzH 0 zero_mem_ω)
      have hz₁ := hnth 1 h1 z hz
      rw [hty _ hz, htx _ hz] at h₁
      rw [tz, nth_rpair₁ hj hyx hz] at h₂
      rw [htx _ hz, th, tz, nth_rpair₁ hj hyx hz] at h₃
      have hHv : nth j (nth j z 1) 0 = H ‘ (nth j (LI c s (nth j x 0)) 0) := by
        refine (hgraph _ hu _ (hnth 0 zero_mem_ω _ hz₁)).2 ⟨_, hnth 1 h1 _ hz₁, fun n hn => ?_⟩
        have := ((hmem n hn _).1 (hzH n hn)).2.2.1
        rw [GraphCond, htx _ hz, th, ta, nth_rpair₁ hj hyx hz] at this
        exact this
      refine ⟨by simpa using h₁, ?_, ?_⟩
      · simp only [kpair.π₁_kpair]
        exact (hWF _ hw).2 ⟨_, h₂, by rw [h₃, hHv]⟩
      · -- the node condition with the index of the two levels
        have hn : jp j (tagOf j y) (tagOf j x) ∈ (ω : M) := by
          have htag : ∀ x ∈ (ω : M) ^ (ω : M), tagOf j x ∈ (ω : M) := fun x hx =>
            value_mem (hnth 0 zero_mem_ω _ (hnth 1 h1 x hx)) zero_mem_ω
          exact jp_mem hj (htag y hy) (htag x hx)
        have := ((hmem _ hn _).1 (hzH _ hn)).2.2.2
        simp only [NodeCond, kpair.π₁_kpair] at this ⊢
        rw [hty _ hz, htx _ hz] at this
        exact this rfl

end ADPlus
