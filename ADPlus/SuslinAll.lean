import ADPlus.SuslinGame
import ADPlus.OrdinalGames
import ADPlus.Derivation

/-!
# Every set of reals is Suslin

`ADReal.isSuslin_of_exists_embeddings`: given the existence of generic embeddings
(`EmbeddingsExist`), every set of reals is `lam`-Suslin for an infinite cardinal `lam` below `Θ`.
The parameter `q` is chosen by Lemma `cut` so that the given set is in `OD q`, the sequence `g` by
Lemma `cf`, and one real `r` codes all levels. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Generic embeddings exist for every parameter and every sequence of sets in the class whose sum
is outside the class. -/
def EmbeddingsExist (M : Type u) [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ {j c F p Bs B : M}, IsDegSys j c F → j ∈ OD p → c ∈ OD p → F ∈ OD p →
    (∀ n ∈ (ω : M), Bs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Bs ‘ n ∈ RealOD p) →
    (∀ x, x ∈ B ↔ x ∈ (ω : M) ^ (ω : M) ∧ nth j x 1 ∈ Bs ‘ ((nth j x 0) ‘ 0)) → B ∉ RealOD p →
    ∃ H Γ : M, ∃ e : M → M → M, KFun₂ (RealOD p) e ∧ IsEmbeddings (RealOD p) j c p H Γ e

/-- Adding a real to the parameter does not change the class. -/
lemma RealOD_kpair {q r j : M} (hj : IsCoding j) (hjq : j ∈ OD q) (hr : r ∈ (ω : M) ^ (ω : M)) :
    RealOD (⟨q, r⟩ₖ : M) = RealOD q := by
  have h1 : (1 : M) ∈ (ω : M) := one_mem_ω
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    have hrs := rpair_mem hj hr hs
    refine ⟨rpair j r s, hrs, OD.subset_of_mem ?_ hx⟩
    have hK := OD.isDefClosed (⟨q, rpair j r s⟩ₖ : M)
    obtain ⟨hq, hp⟩ := of_kpair_OD (self_mem_OD (⟨q, rpair j r s⟩ₖ : M))
    have hj' := OD.subset_of_mem hq hjq
    have hnth : ∀ n ∈ (ω : M), nth j (rpair j r s) n ∈ OD (⟨q, rpair j r s⟩ₖ : M) := fun n hn => by
      have := hK.fun_mem (f := fun v : Fin 3 → M => nth (v 0) (v 1) (v 2)) (by kdefinability)
          (v := ![j, rpair j r s, n])
        (by simp [Fin.forall_fin_succ, hj', hp, ordinal_mem_OD _ (IsOrdinal.nat hn)])
      simpa using this
    have h₀ := hnth 0 zero_mem_ω
    have h₁ := hnth 1 h1
    rw [nth_rpair₀ hj hr hs] at h₀
    rw [nth_rpair₁ hj hr hs] at h₁
    exact hK.kpair_mem (hK.kpair_mem hq h₀) h₁
  · rintro ⟨s, hs, hx⟩
    refine ⟨s, hs, OD.subset_of_mem ?_ hx⟩
    have hK := OD.isDefClosed (⟨⟨q, r⟩ₖ, s⟩ₖ : M)
    obtain ⟨hqr, hs'⟩ := of_kpair_OD (self_mem_OD (⟨⟨q, r⟩ₖ, s⟩ₖ : M))
    exact hK.kpair_mem (of_kpair_OD hqr).1 hs'

/-- A sequence of sets in the class with ranks `g(n)`. -/
lemma IsCut.exists_rank_sequence {q ρ lam g : M} (h : IsCut (RealOD q) ρ lam)
    (hK : IsCutClass (RealOD q)) (hM : M ⊨ ZF)
    (hAD : AD M) (hDC : DCReal M) (hg : g ∈ lam ^ (ω : M)) : ∃ Bs : M, ∀ n ∈ (ω : M),
      (Bs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Bs ‘ n ∈ RealOD q) ∧ ρ ‘ (Bs ‘ n) = g ‘ n := by
  have hKd := hK.definable
  obtain ⟨X, hX⟩ := separation_exists (℘ ((ω : M) ^ (ω : M))) (fun A => A ∈ RealOD q)
      (by clear * - hKd; definability)
  obtain ⟨G, hG, hGd, hGX⟩ := h.isRealImage hM hAD hDC (X := X) fun A hA =>
    ⟨mem_power_iff.1 ((hX A).1 hA).1, ((hX A).1 hA).2⟩
  obtain ⟨f, hf, hfs⟩ := hDC.exists_seq (fun n x => x ∈ (ω : M) ^ (ω : M) ∧ G ‘ x ∈ X ∧ ρ ‘ (G ‘ x)
      = g ‘ n)
    (by clear * -; definability) (fun n hn => by
      obtain ⟨B₀, hB₀, hB₀r⟩ := h.attained
      obtain ⟨C, hC, hCr⟩ := h.rk.exists_eq hM hAD hDC hB₀ (hB₀r.symm ▸ value_mem hg hn)
      have hCK := (h.mem_iff C hC).2 (hCr.symm ▸ value_mem hg hn)
      have hCX := (hX C).2 ⟨mem_power_iff.2 hC, hCK⟩
      obtain ⟨x, hx⟩ := mem_range_iff.1 (hGX C hCX)
      have hv := value_eq hG.mem_function hx
      exact ⟨x, hGd x (mem_domain_of_kpair_mem hx), hv.symm ▸ hCX, hv.symm ▸ hCr⟩) fun _ _ h => h.1
  obtain ⟨Bs, hBs⟩ := exists_graph' (ω : M) (fun n => G ‘ (f ‘ n)) (by clear * -; definability)
  refine ⟨Bs, fun n hn => ?_⟩
  obtain ⟨-, h₁, h₂⟩ := hfs n hn
  rw [hBs n hn]
  exact ⟨⟨mem_power_iff.1 ((hX _).1 h₁).1, ((hX _).1 h₁).2⟩, h₂⟩

/-- The sum of a sequence of sets with cofinal ranks is outside the class. -/
lemma IsCut.sum_not_mem {q ρ lam g j Bs B : M} (h : IsCut (RealOD q) ρ lam) (hj : IsCoding j)
    (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n)
    (hBs : ∀ n ∈ (ω : M), (Bs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Bs ‘ n ∈ RealOD q) ∧ ρ ‘ (Bs ‘ n) = g ‘ n)
    (hB : ∀ x, x ∈ B ↔ x ∈ (ω : M) ^ (ω : M) ∧ nth j x 1 ∈ Bs ‘ ((nth j x 0) ‘ 0))
        : B ∉ RealOD q := by
  intro hBK
  have hBR : B ⊆ (ω : M) ^ (ω : M) := fun x hx => ((hB x).1 hx).1
  have hρB := (h.mem_iff B hBR).1 hBK
  obtain ⟨n, hn, hlt⟩ := hcof _ hρB
  obtain ⟨d, hd, hdn⟩ := exists_digit hn
  have hle : WLE (Bs ‘ n) B := by
    refine ContFn.wle (L := fun x => rpair j d x) ((ContFn.const hd).rpair hj .id)
        (by definability) fun x => ?_
    constructor
    · intro hx
      have hxR := (hBs n hn).1.1 x hx
      exact ⟨hxR, (hB _).2 ⟨rpair_mem hj hd hxR,
          by rw [nth_rpair₀ hj hd hxR, nth_rpair₁ hj hd hxR, hdn]; exact hx⟩⟩
    · rintro ⟨hxR, hx⟩
      have := ((hB _).1 hx).2
      rwa [nth_rpair₀ hj hd hxR, nth_rpair₁ hj hd hxR, hdn] at this
  have := h.rk.le_of_wle hBR hle
  rw [(hBs n hn).2] at this
  exact mem_irrefl _ (this _ hlt)

/-- A sequence given by values is a function on `ω`. -/
lemma exists_function_of_values (Z : M) : ∃ Z' Y : M, Z' ∈ Y ^ (ω : M) ∧
    (∀ n ∈ (ω : M), Z' ‘ n = Z ‘ n) ∧
    ∀ y ∈ Y, ∃ n ∈ (ω : M), y = Z ‘ n := by
  obtain ⟨Y, hY⟩ := replacement_exists (ω : M) (fun n => Z ‘ n) (by definability)
  obtain ⟨Z', hZ', hr⟩ := exists_graph (X := (ω : M)) (Y := Y) (fun n => Z ‘ n) (by definability)
      fun n hn =>
    (hY _).2 ⟨n, hn, rfl⟩
  exact ⟨Z', Y, hZ', fun n hn => value_eq hZ' ((hr _ _).2 ⟨hn, rfl⟩), fun y hy => (hY y).1 hy⟩

/-- **Every set of reals is Suslin**, given the embeddings. -/
theorem ADReal.isSuslin_of_embeddingsExist (hE : EmbeddingsExist M) (hM : M ⊨ ZF) (hR : ADReal M)
    {A : M}
    (hA : A ⊆ (ω : M) ^ (ω : M)) : ∃ lam : M, IsInfCard lam ∧ BelowTheta ((ω : M) ^ (ω : M)) lam ∧
      IsSuslinAt ((ω : M) ^ (ω : M)) A lam := by
  have hAD := hR.ad hM
  have hDC := hR.dcReal hM
  obtain ⟨j, c, F, h⟩ := exists_isDegSys (M := M)
  obtain ⟨q, ρ, lam, hq, hK, hcut, g, hg, hcof⟩ := hR.exists_cut_cof_omega hM ⟨A, ⟨j, ⟨c, F⟩ₖ⟩ₖ⟩ₖ
  obtain ⟨hAq, h₁⟩ := of_kpair_OD hq
  obtain ⟨hj, h₂⟩ := of_kpair_OD h₁
  obtain ⟨hc, hF⟩ := of_kpair_OD h₂
  -- one real for all levels
  obtain ⟨r, hr, Z₀, hZ₀⟩ := hcut.exists_levels hK hM hR h.coding hj hg
  obtain ⟨Z, Y, hZY, hZv, hYv⟩ := exists_function_of_values Z₀
  have hqp := (of_kpair_OD (self_mem_OD (⟨q, r⟩ₖ : M))).1
  have hRO := RealOD_kpair h.coding hj hr
  have hZ : IsLevels j ⟨q, r⟩ₖ g Z := fun n hn => by rw [hZv n hn]; exact hZ₀ n hn
  have hZf : ∃ Y : M, Z ∈ Y ^ (ω : M) ∧ ∀ y ∈ Y, y ∈ RealOD q := ⟨Y, hZY, fun y hy => by
    obtain ⟨n, hn, rfl⟩ := hYv y hy
    exact ⟨r, hr, (hZ₀ n hn).1⟩⟩
  -- a set of rank `lam` as a sum of sets in the class
  obtain ⟨Bs, hBs⟩ := hcut.exists_rank_sequence hK hM hAD hDC hg
  obtain ⟨B, hB⟩ := separation_exists ((ω : M) ^ (ω : M))
      (fun x => nth j x 1 ∈ Bs ‘ ((nth j x 0) ‘ 0)) (by definability)
  have hBK := hcut.sum_not_mem h.coding hcof hBs hB
  obtain ⟨H, Γ, e, he, hemb⟩ := hE h (OD.subset_of_mem hqp hj) (OD.subset_of_mem hqp hc)
      (OD.subset_of_mem hqp hF)
    (fun n hn => by rw [hRO]; exact (hBs n hn).1) hB (by rwa [hRO])
  rw [hRO] at he hemb
  exact ⟨lam, hcut.isInfCard hK hM hAD hDC, hcut.belowTheta hM,
    hR.isSuslinAt_of_embeddings hM h hj hc hF hqp hK hcut hg hcof hZ hZf he hemb hA
      (OD_subset_RealOD q hAq)⟩

/-- **The main theorem**, given the embeddings: in every model of ZF + `AD_ℝ` every set of reals is
Suslin and `AD⁺` holds. -/
theorem ADReal.main_of_embeddingsExist (hE : EmbeddingsExist M) (hM : M ⊨ ZF) (hR : ADReal M) :
    AllSuslin M ∧ ADPlusAxiom M := by
  have hS : AllSuslin M := fun R A hRr hA => by
    obtain rfl := isReals_iff.1 hRr
    obtain ⟨lam, h₁, -, h₂⟩ := hR.isSuslin_of_embeddingsExist hE hM fun x hx => hA x hx
    exact ⟨lam, h₁, h₂⟩
  refine ⟨hS, hR.dcReal hM, fun R A hRr hA => ?_, hR.ordinalDet hM hS⟩
  obtain rfl := isReals_iff.1 hRr
  exact hR.isInfBorel hM fun x hx => hA x hx

end ADPlus
