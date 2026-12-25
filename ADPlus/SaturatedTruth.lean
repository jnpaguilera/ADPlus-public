import ADPlus.SaturatedSets

/-!
# Truth along generic reals

Let `x ∈ OD p` be a real, `q ∈ OD p` and `U` a nonprincipal ultrafilter as in `IsUF p U`. For
every `W ∈ IB q (ω ^ ω)` there is a saturated set `V ∈ OD p` of finite sequences such that for
every generic real `g` the real `x ⊕ g` is in `W` iff the initial segments of `g` are eventually
in `V` (`exists_truthSat`). The proof is by induction on `W`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `V` decides `x ⊕ g ∈ W` for all generic `g`. -/
def TruthSat (p U j x W V : M) : Prop := (V ∈ OD p ∧ V ⊆ finSeq (ω : M) ∧ Sat U V) ∧
  ∀ g, Gen p U g → (rpair j x g ∈ W ↔ Ev g V)

lemma TruthSat.kdef {K : Set M} {p U j x : M} (hp : KElem K p) (hU : KElem K U) (hj : KElem K j)
    (hx : KElem K x) : KDef₂ K (TruthSat p U j x) := by
  unfold TruthSat; kdefinability

section
variable {p U j x : M} (hU : IsUF p U)
include hU

lemma truthSat_true {W : M} (h : ∀ g, Gen p U g → rpair j x g ∈ W) :
    TruthSat p U j x W (finSeq (ω : M)) := by
  refine ⟨⟨OD.seqs p, subset_refl _, fun s hs => iff_of_true hs ?_⟩, fun g hg =>
    iff_of_true (h g hg) ⟨0, zero_mem_ω, fun k hk _ => restrict_mem_finSeq hg.1 hk⟩⟩
  have : nxt (finSeq (ω : M)) s = ω := by
    ext i; rw [mem_nxt_iff]; exact ⟨fun h => h.1, fun h => ⟨h, (append_fs hs h).1⟩⟩
  rw [this]; exact hU.omega

lemma truthSat_false {W : M} (h : ∀ g, Gen p U g → rpair j x g ∉ W) :
    TruthSat p U j x W (∅ : M) := by
  refine ⟨⟨(OD.isDefClosed p).empty_mem, by simp, fun s hs => iff_of_false not_mem_empty ?_⟩,
    fun g hg => iff_of_false (h g hg) fun ⟨n, hn, h'⟩ => not_mem_empty (h' n hn (subset_refl _))⟩
  have : nxt (∅ : M) s = ∅ := by
    ext i; rw [mem_nxt_iff]; exact ⟨fun h => absurd h.2 not_mem_empty,
      fun h => absurd h not_mem_empty⟩
  rw [this]; exact hU.not_empty

/-- The test `g(k) = m`. -/
lemma exists_truthSat_digit {W k m : M} (hk : k ∈ (ω : M)) (hm : m ∈ (ω : M))
    (h : ∀ g, Gen p U g → (rpair j x g ∈ W ↔ g ‘ k = m)) : ∃ V, TruthSat p U j x W V := by
  obtain ⟨V, hV, hVm⟩ := (OD.isDefClosed p).sep_mem (A := finSeq (ω : M))
    (P := fun s => k ∈ domain s ∧ s ‘ k = m) (by
      have h₁ : KElem (OD p) k := .of_mem (OD.nat hk)
      have h₂ : KElem (OD p) m := .of_mem (OD.nat hm)
      clear * - h₁ h₂; kdefinability) (OD.seqs p)
  refine ⟨V, ⟨hV, fun s hs => ((hVm s).1 hs).1, fun s hs => ?_⟩, fun g hg => (h g hg).trans ?_⟩
  · obtain ⟨hl, hsl⟩ := fs_dom hs
    have hd : ∀ i ∈ (ω : M), domain (append s i) = succ (domain s) := fun i hi =>
      domain_eq_of_mem_function (append_mem_function hsl hi)
    have hn : ∀ i, i ∈ nxt V s ↔ i ∈ (ω : M) ∧ k ∈ succ (domain s) ∧ (append s i) ‘ k = m :=
        fun i => by
      rw [mem_nxt_iff, hVm]
      exact and_congr_right fun hi => by
        rw [hd i hi]; exact ⟨fun h => h.2, fun h => ⟨(append_fs hs hi).1, h⟩⟩
    by_cases hkl : k ∈ domain s
    · have hv : ∀ i ∈ (ω : M), (append s i) ‘ k = s ‘ k := fun i hi => by
        have h₁ := append_mem_function hsl hi
        rw [← value_restrict' h₁ (fun z hz => mem_succ_iff.2 (.inr hz)) hkl, append_restrict hsl hi]
      rw [hVm]
      by_cases hsm : s ‘ k = m
      · refine iff_of_true ⟨hs, hkl, hsm⟩ ?_
        rw [show nxt V s = ω by
          ext i; rw [hn]
          exact ⟨fun h => h.1, fun hi => ⟨hi, mem_succ_iff.2 (.inr hkl), (hv i hi).trans hsm⟩⟩]
        exact hU.omega
      · refine iff_of_false (fun h => hsm h.2.2) ?_
        rw [show nxt V s = ∅ by
          ext i; rw [hn]
          exact iff_of_false (fun h => hsm ((hv i h.1).symm.trans h.2.2)) not_mem_empty]
        exact hU.not_empty
    · refine iff_of_false (fun h => hkl ((hVm s).1 h).2.1) fun hU' => ?_
      obtain ⟨i, hi, him⟩ := hU.unbounded _ hU' _ (ω_succ_closed hm)
      obtain ⟨hiω, h₁, h₂⟩ := (hn i).1 hi
      obtain rfl := (mem_succ_iff.1 h₁).resolve_right hkl
      rw [append_value hsl hiω] at h₂
      exact him (h₂ ▸ mem_succ_self i)
  · constructor
    · intro hgk
      refine ⟨_, ω_succ_closed hk, fun l hl hkl => (hVm _).2 ⟨restrict_mem_finSeq hg.1 hl, ?_, ?_⟩⟩
      · rw [domain_restrict_of_play hg.1 hl]; exact hkl k (mem_succ_self k)
      · rw [value_restrict hg.1 hl (hkl k (mem_succ_self k)), hgk]
    · rintro ⟨n, hn, h'⟩
      obtain ⟨l, hl, hnl, -⟩ := exists_nat_max hn hk
      obtain ⟨-, h₁, h₂⟩ := (hVm _).1 (h' l hl hnl)
      rw [domain_restrict_of_play hg.1 hl] at h₁
      rw [← h₂, value_restrict hg.1 hl h₁]

lemma exists_truthSat_basic {n m : M} (hj : IsCoding j) (hx : x ∈ (ω : M) ^ (ω : M))
    (hn : n ∈ (ω : M)) (hm : m ∈ (ω : M)) :
    ∃ V, TruthSat p U j x (basicSet ((ω : M) ^ (ω : M)) n m) V := by
  have hW : ∀ g, Gen p U g → (rpair j x g ∈ basicSet ((ω : M) ^ (ω : M)) n m ↔
      (rpair j x g) ‘ n = m) := fun g hg =>
    mem_basicSet_iff.trans (and_iff_right (rpair_mem hj hx hg.1))
  by_cases h₁ : ∃ k ∈ (ω : M), n = (j ‘ 1) ‘ k
  · obtain ⟨k, hk, rfl⟩ := h₁
    exact exists_truthSat_digit hU hk hm fun g hg => by
      rw [hW g hg, rpair_digit₁ hj hx hg.1 hk]
  -- otherwise the digit does not depend on `g`
  have hconst : ∃ a, ∀ g, Gen p U g → (rpair j x g) ‘ n = a := by
    by_cases h₀ : ∃ k ∈ (ω : M), n = (j ‘ 0) ‘ k
    · obtain ⟨k, hk, rfl⟩ := h₀
      exact ⟨x ‘ k, fun g hg => rpair_digit₀ hj hx hg.1 hk⟩
    · exact ⟨0, fun g hg => rpair_digit₂ hj hx hg.1 hn fun k hk =>
        ⟨fun h => h₀ ⟨k, hk, h⟩, fun h => h₁ ⟨k, hk, h⟩⟩⟩
  obtain ⟨a, ha⟩ := hconst
  by_cases ham : a = m
  · exact ⟨_, truthSat_true hU fun g hg => (hW g hg).2 ((ha g hg).trans ham)⟩
  · exact ⟨_, truthSat_false hU fun g hg h => ham ((ha g hg).symm.trans ((hW g hg).1 h))⟩

lemma TruthSat.compl {W V : M} (hj : IsCoding j) (hx : x ∈ (ω : M) ^ (ω : M))
    (h : TruthSat p U j x W V) :
    TruthSat p U j x (((ω : M) ^ (ω : M)) \ W) (finSeq (ω : M) \ V) := by
  obtain ⟨⟨hV, -, hs⟩, ht⟩ := h
  refine ⟨⟨(OD.isDefClosed p).sdiff_mem (OD.seqs p) hV, fun s hs => (mem_sdiff_iff.1 hs).1,
    hs.compl hU hV⟩, fun g hg => ?_⟩
  rw [mem_sdiff_iff, ht g hg]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨n, hn, h'⟩ := (hs.dichotomy hU hV hg).resolve_left h
    exact ⟨n, hn, fun k hk hnk => mem_sdiff_iff.2 ⟨restrict_mem_finSeq hg.1 hk, h' k hk hnk⟩⟩
  · rintro ⟨n, hn, h'⟩
    exact ⟨rpair_mem hj hx hg.1, fun h => h.not_both hn fun k hk hnk =>
      (mem_sdiff_iff.1 (h' k hk hnk)).2⟩

/-- The union step. -/
lemma exists_truthSat_sUnion {q E : M} (hq : q ∈ OD p) (hE : E ∈ OD q)
    (hEq : ∀ C ∈ E, C ∈ OD q) (hjp : j ∈ OD p) (hxp : x ∈ OD p)
    (h : ∀ C ∈ E, ∃ V, TruthSat p U j x C V) : ∃ V, TruthSat p U j x (⋃ˢ E) V := by
  have hEp := OD.subset_of_mem hq hE
  obtain ⟨f, hf, hfs⟩ := OD.choice hEp (TruthSat p U j x)
    (TruthSat.kdef (.of_mem (self_mem_OD p)) (.of_mem hU.mem) (.of_mem hjp) (.of_mem hxp))
    fun C hC => (h C hC).imp fun V hV => ⟨hV.1.1, hV⟩
  obtain ⟨V₀, hV₀, hV₀m⟩ := (OD.isDefClosed p).sep_mem (A := finSeq (ω : M))
    (P := fun s => ∃ C ∈ E, s ∈ f ‘ C) (by
      have h₁ : KElem (OD p) E := .of_mem hEp
      have h₂ : KElem (OD p) f := .of_mem hf
      clear * - h₁ h₂; kdefinability) (OD.seqs p)
  obtain ⟨V, hV, hVs, hV₀V, hsat, hVm⟩ := exists_saturation hU hV₀
    (fun s hs => ((hV₀m s).1 hs).1) fun s hs => by
      obtain ⟨hsf, C, hC, hsC⟩ := (hV₀m s).1 hs
      refine hU.up _ (((hfs C hC).2.1.2.2 s hsf).1 hsC) _ (IsUF.nxt_mem_OD hV₀ hsf)
        (fun i hi => (mem_nxt_iff.1 hi).1) fun i hi => ?_
      obtain ⟨hi, hi'⟩ := mem_nxt_iff.1 hi
      exact mem_nxt_iff.2 ⟨hi, (hV₀m _).2 ⟨(append_fs hsf hi).1, C, hC, hi'⟩⟩
  refine ⟨V, ⟨hV, hVs, hsat⟩, fun g hg => ?_⟩
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨C, hC, hgC⟩
    obtain ⟨n, hn, h'⟩ := ((hfs C hC).2.2 g hg).1 hgC
    exact ⟨n, hn, fun k hk hnk => hV₀V _ ((hV₀m _).2 ⟨restrict_mem_finSeq hg.1 hk, C, hC,
      h' k hk hnk⟩)⟩
  · intro hev
    obtain ⟨C, hC, hgC⟩ := exists_part hU hq hEp hEq hf (fun C hC => (hfs C hC).2.1.2.2) hV₀m hg
      fun m hm => exists_mem_of_ev hU hV₀ hVm hg hev hm
    exact ⟨C, hC, ((hfs C hC).2.2 g hg).2 hgC⟩

/-- **Truth along generic reals.** -/
theorem exists_truthSat {q : M} (hj : IsCoding j) (hq : q ∈ OD p) (hjp : j ∈ OD p) (hxp : x ∈ OD p)
    (hx : x ∈ (ω : M) ^ (ω : M)) : ∀ W ∈ IB q ((ω : M) ^ (ω : M)), ∃ V, TruthSat p U j x W V := by
  refine IB.induction (reals_mem_OD q) (subset_refl _) (P := fun W => ∃ V, TruthSat p U j x W V) ?_
    (fun n hn m hm => exists_truthSat_basic hU hj hx hn hm)
    (fun W _ ⟨V, hV⟩ => ⟨_, hV.compl hU hj hx⟩) fun E hE h => ?_
  · have := TruthSat.kdef (K := Set.univ) (kelem_univ p) (kelem_univ U) (kelem_univ j)
      (kelem_univ x)
    refine KDef.definable (K := Set.univ) (k := 1) ?_
    clear * - this; kdefinability
  · exact exists_truthSat_sUnion hU hq hE (fun C hC => IB.mem_OD (h C hC).1) hjp hxp
      fun C hC => (h C hC).2

end

end ADPlus
