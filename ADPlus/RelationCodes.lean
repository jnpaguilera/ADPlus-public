import ADPlus.LevelCodes

/-!
# Relations on the cut coded by reals

Let `g : ω → lam` be cofinal and let `Z` give codes of all levels in `OD p` (`IsCut.exists_levels`).
A real `v` codes a relation on `lam`: the pair `(ξ, η)` is decided by the coordinate `v_n`, where
`n` is the least index with `ξ, η ≤ g(n)` (`InCode`).

* `exists_relation_code`: every relation on `lam` is coded by a real.
* `inCode_mem_IB`: for fixed `ξ`, `η` the set of all `v` that code a relation containing `(ξ, η)` is
in `IB p`.

These replace Lemmas `levelcodes` and `codes` of the manuscript, which code trees on the increasing
sequence of ordinals `g(n)`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `n` is the least index with `ξ, η ≤ g(n)`. -/
def LeastIndex (g ξ η n : M) : Prop := n ∈ (ω : M) ∧ (ξ ∈ succ (g ‘ n) ∧ η ∈ succ (g ‘ n)) ∧
  ∀ m ∈ n, ¬ (ξ ∈ succ (g ‘ m) ∧ η ∈ succ (g ‘ m))

instance LeastIndex.kdefinable {K : Set M} : KDef₄ K (LeastIndex : M → M → M → M → Prop) := by
  unfold LeastIndex; kdefinability

instance LeastIndex.definable : ℒₛₑₜ-relation₄[M] LeastIndex := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma LeastIndex.unique {g ξ η n m : M} (h : LeastIndex g ξ η n) (h' : LeastIndex g ξ η m)
    : n = m := by
  have := IsOrdinal.nat h.1
  have := IsOrdinal.nat h'.1
  rcases IsOrdinal.mem_trichotomy (α := n) (β := m) with h₁ | h₁ | h₁
  · exact absurd h.2.1 (h'.2.2 _ h₁)
  · exact h₁
  · exact absurd h'.2.1 (h.2.2 _ h₁)

lemma exists_leastIndex {g ξ η n : M} (hn : n ∈ (ω : M)) (hξ : ξ ∈ succ (g ‘ n))
    (hη : η ∈ succ (g ‘ n)) :
    ∃ m, LeastIndex g ξ η m := by
  obtain ⟨m, ⟨-, ⟨hm, h₁⟩, h₂⟩, -⟩ := exists_least_ordinal (fun n => n ∈ (ω : M) ∧ ξ ∈ succ (g ‘ n)
      ∧ η ∈ succ (g ‘ n))
    (by clear * -; definability) ⟨n, IsOrdinal.nat hn, hn, hξ, hη⟩
  exact ⟨m, hm, h₁, fun k hk h => h₂ k hk ⟨IsTransitive.ω.transitive _ hm _ hk, h⟩⟩

/-- For a cofinal sequence every pair of ordinals below `lam` has an index. -/
lemma exists_index {g lam ξ η : M} (hlam : IsOrdinal lam) (hg : g ∈ lam ^ (ω : M))
    (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n) (hξ : ξ ∈ lam) (hη : η ∈ lam) : ∃ n,
        LeastIndex g ξ η n := by
  have : IsOrdinal ξ := .of_mem hξ
  have : IsOrdinal η := .of_mem hη
  have key : ∀ ξ ∈ lam, ∀ η ∈ lam, ξ ⊆ η → ∃ n, LeastIndex g ξ η n := fun ξ hξ η hη hsub => by
    have hξo : IsOrdinal ξ := .of_mem hξ
    have hηo : IsOrdinal η := .of_mem hη
    obtain ⟨n, hn, h⟩ := hcof η hη
    have hgn : IsOrdinal (g ‘ n) := .of_mem (value_mem hg hn)
    refine exists_leastIndex hn (mem_succ_iff.2 (.inr ?_)) (mem_succ_iff.2 (.inr h))
    rcases IsOrdinal.subset_iff.1 hsub with rfl | h'
    exacts [h, hgn.transitive _ h _ h']
  rcases IsOrdinal.subset_or_supset ξ η with h | h
  · exact key ξ hξ η hη h
  · obtain ⟨n, h₁, ⟨h₂, h₃⟩, h₄⟩ := key η hη ξ hξ h
    exact ⟨n, h₁, ⟨h₃, h₂⟩, fun m hm h => h₄ m hm ⟨h.2, h.1⟩⟩

/-- The real `v` codes a relation that contains the pair `(ξ, η)`. -/
def InCode (u v ξ η : M) : Prop := ∃ n, LeastIndex (kpair.π₁ (kpair.π₂ u)) ξ η n ∧
  ⟨nth (kpair.π₁ u) v n, ⟨ξ, η⟩ₖ⟩ₖ ∈ kpair.π₂ ((kpair.π₂ (kpair.π₂ u)) ‘ n)

instance InCode.kdefinable {K : Set M} : KDef₄ K (InCode : M → M → M → M → Prop) :=
    by unfold InCode; kdefinability

instance InCode.definable : ℒₛₑₜ-relation₄[M] InCode := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- `Z` gives codes of all levels. -/
def IsLevels (j p g Z : M) : Prop := ∀ n ∈ (ω : M), Z ‘ n ∈ OD p ∧ GoodLevel j p (g ‘ n) (Z ‘ n)

/-- **Every relation on `lam` is coded by a real.** -/
theorem exists_relation_code (hDC : DCReal M) {j p g Z lam A : M} (hj : IsCoding j)
    (hZ : IsLevels j p g Z)
    (hlam : IsOrdinal lam) (hg : g ∈ lam ^ (ω : M)) (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n) :
    ∃ v ∈ (ω : M) ^ (ω : M), ∀ ξ ∈ lam, ∀ η ∈ lam, InCode ⟨j, ⟨g, Z⟩ₖ⟩ₖ v ξ η ↔ ⟨ξ, η⟩ₖ ∈ A := by
  obtain ⟨f, hf, hfs⟩ := hDC.exists_seq (fun n x => x ∈ (ω : M) ^ (ω : M) ∧
    ∀ y ∈ succ (g ‘ n) ×ˢ succ (g ‘ n), ⟨x, y⟩ₖ ∈ kpair.π₂ (Z ‘ n) ↔ y ∈ A)
        (by clear * -; definability) (fun n hn => by
      obtain ⟨x, hx, h⟩ := (hZ n hn).2.2.1 (A ∩ (succ (g ‘ n) ×ˢ succ (g ‘ n)))
        (mem_power_iff.2 fun y hy => (mem_inter_iff.1 hy).2)
      exact ⟨x, hx, fun y hy => by rw [h y hy, mem_inter_iff]; exact ⟨fun h => h.1, fun h =>
          ⟨h, hy⟩⟩⟩) fun _ _ h => h.1
  obtain ⟨v, hv, hvf⟩ := exists_code hj hf
  refine ⟨v, hv, fun ξ hξ η hη => ?_⟩
  obtain ⟨n, hn⟩ := exists_index hlam hg hcof hξ hη
  have hmem := (hfs n hn.1).2 ⟨ξ, η⟩ₖ (kpair_mem_iff.2 hn.2.1)
  rw [← hvf n hn.1] at hmem
  simp only [InCode, kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain rfl := hm.unique hn
    exact hmem.1 h
  · exact fun h => ⟨n, hn, hmem.2 h⟩

section
variable {j c F p : M} (hM : M ⊨ ZF) (hR : ADReal M) (h : IsDegSys j c F) (hj : j ∈ OD p)
    (hF : F ∈ OD p)
include hM hR h hj hF

/-- The reals of a given `φ`-rank. -/
lemma fiber_mem_IB {φ γ ξ : M} (hγ : IsOrdinal γ) (hφp : φ ∈ OD p)
    (hφ : Onto φ ((ω : M) ^ (ω : M)) (succ γ))
    (hlt : ltSet j φ ∈ IB p ((ω : M) ^ (ω : M))) (hξ : IsOrdinal ξ) {A : M}
    (hA : ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ φ ‘ x = ξ) : A ∈ IB p ((ω : M) ^ (ω : M)) := by
  have : A = belowSet φ (succ ξ) \ belowSet φ ξ := by
    ext x
    rw [hA, mem_sdiff_iff, mem_belowSet_iff, mem_belowSet_iff]
    constructor
    · rintro ⟨hx, h'⟩
      exact ⟨⟨hx, by rw [h']; simp⟩, fun h'' => mem_irrefl _ (h' ▸ h''.2)⟩
    · rintro ⟨⟨hx, h'⟩, h''⟩
      exact ⟨hx, (mem_succ_iff.1 h').resolve_right fun h => h'' ⟨hx, h⟩⟩
  rw [this]
  exact IB.sdiff (reals_mem_OD p) (belowSet_mem_IB hM hR h hj hF hγ hφp hφ hlt hξ.succ)
    (belowSet_mem_IB hM hR h hj hF hγ hφp hφ hlt hξ)

/-- One coordinate test. -/
theorem levelTest_mem_IB {γ z ξ η : M} (hγ : IsOrdinal γ) (hz : z ∈ OD p) (hg : GoodLevel j p γ z)
    (hξ : ξ ∈ succ γ)
    (hη : η ∈ succ γ) {A : M} (hA : ∀ v, v ∈ A ↔ v ∈ (ω : M) ^ (ω : M) ∧
        ⟨v, ⟨ξ, η⟩ₖ⟩ₖ ∈ kpair.π₂ z) :
    A ∈ IB p ((ω : M) ^ (ω : M)) := by
  obtain ⟨hφ, -, hlt, hpair⟩ := hg
  have hφp : kpair.π₁ z ∈ OD p := by
    have := (OD.isDefClosed p).fun_mem (f := fun v : Fin 1 → M => kpair.π₁ (v 0))
        (by kdefinability) (v := ![z])
      (by simpa using hz)
    simpa using this
  have h1ω : (1 : M) ∈ (ω : M) := one_mem_ω
  have hjK : KElem (OD p) j := .of_mem hj
  have h1K := one_kelem (K := OD p)
  have hc₀ := ContFn.nth h.coding (zero_mem_ω (V := M))
  have hc₁ := ContFn.nth h.coding h1ω
  have hd₁ : ℒₛₑₜ-function₁ (fun w : M => nth j w 1) := by definability
  have hc₁₀ : ContFn (fun w : M => nth j (nth j w 1) 0) := hc₀.comp hc₁ hd₁
  have hc₁₁ : ContFn (fun w : M => nth j (nth j w 1) 1) := hc₁.comp hc₁ hd₁
  generalize kpair.π₁ z = φ at *
  generalize kpair.π₂ z = U at *
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => φ ‘ x = ξ)
      (by clear * -; definability)
  obtain ⟨Q, hQ⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => φ ‘ x = η)
      (by clear * -; definability)
  have hPI := fiber_mem_IB hM hR h hj hF hγ hφp hφ hlt (.of_mem (h := hγ.succ) hξ) hP
  have hQI := fiber_mem_IB hM hR h hj hF hγ hφp hφ hlt (.of_mem (h := hγ.succ) hη) hQ
  obtain ⟨P', hP'⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun w => nth j (nth j w 1) 0 ∈ P)
      (by clear * -; definability)
  obtain ⟨Q', hQ'⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun w => nth j (nth j w 1) 1 ∈ Q)
      (by clear * -; definability)
  have hP'I := IB.preimage hc₁₀ (by clear * - hjK h1K; kdefinability) _ hPI P' hP'
  have hQ'I := IB.preimage hc₁₁ (by clear * - hjK h1K; kdefinability) _ hQI Q' hQ'
  have hWI := IB.inter (reals_mem_OD p) hpair (IB.inter (reals_mem_OD p) hP'I hQ'I)
  refine hR.proj_mem_IB hM h hj hF hWI fun v => ?_
  rw [hA]
  constructor
  · rintro ⟨hv, hvU⟩
    obtain ⟨a, ha, haξ⟩ := hφ.2 ξ hξ
    obtain ⟨b, hb, hbη⟩ := hφ.2 η hη
    have hab := rpair_mem h.coding ha hb
    have hw := rpair_mem h.coding hv hab
    have e₀ := nth_rpair₀ h.coding hv hab
    have e₁ := nth_rpair₁ h.coding hv hab
    have e₂ := nth_rpair₀ h.coding ha hb
    have e₃ := nth_rpair₁ h.coding ha hb
    refine ⟨rpair j v (rpair j a b), mem_inter_iff.2 ⟨mem_pairSet_iff.2 ⟨hw, ?_⟩,
        mem_inter_iff.2 ⟨(hP' _).2 ⟨hw, ?_⟩,
      (hQ' _).2 ⟨hw, ?_⟩⟩⟩, e₀⟩
    · rw [e₀, e₁, e₂, e₃, haξ, hbη]; exact hvU
    · rw [e₁, e₂]; exact (hP a).2 ⟨ha, haξ⟩
    · rw [e₁, e₃]; exact (hQ b).2 ⟨hb, hbη⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwU, hw'⟩ := mem_inter_iff.1 hw
    obtain ⟨hwP, hwQ⟩ := mem_inter_iff.1 hw'
    obtain ⟨hwR, hwU⟩ := mem_pairSet_iff.1 hwU
    rw [((hP _).1 ((hP' w).1 hwP).2).2, ((hQ _).1 ((hQ' w).1 hwQ).2).2] at hwU
    exact ⟨hc₀.mem w hwR, hwU⟩

/-- **Coordinate tests are generated.** -/
theorem inCode_mem_IB {g Z lam ξ η : M} (hZ : IsLevels j p g Z) (hlam : IsOrdinal lam)
    (hg : g ∈ lam ^ (ω : M))
    (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n) (hξ : ξ ∈ lam) (hη : η ∈ lam) {A : M}
    (hA : ∀ v, v ∈ A ↔ v ∈ (ω : M) ^ (ω : M) ∧ InCode ⟨j, ⟨g, Z⟩ₖ⟩ₖ v ξ η)
        : A ∈ IB p ((ω : M) ^ (ω : M)) := by
  obtain ⟨n, hn⟩ := exists_index hlam hg hcof hξ hη
  obtain ⟨hZp, hZg⟩ := hZ n hn.1
  obtain ⟨T, hT⟩ := separation_exists ((ω : M) ^ (ω : M))
      (fun v => ⟨v, ⟨ξ, η⟩ₖ⟩ₖ ∈ kpair.π₂ (Z ‘ n)) (by clear * -; definability)
  have hTI := levelTest_mem_IB hM hR h hj hF (.of_mem (h := hlam) (value_mem hg hn.1))
      hZp hZg hn.2.1.1 hn.2.1.2 hT
  have hjK : KElem (OD p) j := .of_mem hj
  have hnK : KElem (OD p) n := .of_mem (ordinal_mem_OD _ (IsOrdinal.nat hn.1))
  refine IB.preimage (ContFn.nth h.coding hn.1) (by clear * - hjK hnK; kdefinability)
      _ hTI A fun v => ?_
  rw [hA, hT]
  refine and_congr_right fun hv => ?_
  simp only [InCode, kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · rintro ⟨m, hm, h'⟩
    obtain rfl := hm.unique hn
    exact ⟨(ContFn.nth h.coding hm.1).mem v hv, h'⟩
  · rintro ⟨-, h'⟩; exact ⟨n, hn, h'⟩

end

end ADPlus
