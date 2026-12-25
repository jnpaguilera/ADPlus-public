import ADPlus.SuslinForm
import ADPlus.RankBound

/-!
# The game (Theorem `suslin`)

Player I plays a real `rpair j u y`, player II a real `v`. Player II wins if `y` is not a value
`e (H u) z` of the embedding given by `u`, or if it is and `z ∈ C` iff the relation on `lam` coded
by `v` is illfounded.

* If player II wins by a strategy `t`, let player I play `u = t`. The tests on the answers of player
  II are locally constant in `z`, so `C` is `lam`-Suslin.
* If player I wins, then wellfoundedness of coded relations has a simple definition. The resulting
  wellfounded relation on the reals has as many ranks as there are wellorders of subsets of `lam`,
which contradicts the rank bound.

The embeddings are an input here (`IsEmbeddings`); they are constructed in the module on generic
embeddings. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `H` gives for every real `u` a code of an injective function `e (H u)` on the reals, along which
all tests in `IB p` on the answers to `u` are locally constant, and the graph of `H` is a projection
of a countable intersection of members of `K`. -/
structure IsEmbeddings (K : Set M) (j c p H Γ : M) (e : M → M → M) : Prop where
  real : ∀ u ∈ (ω : M) ^ (ω : M), H ‘ u ∈ (ω : M) ^ (ω : M)
  mem : ∀ u ∈ (ω : M) ^ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M), e (H ‘ u) z ∈ (ω : M) ^ (ω : M)
  inj : ∀ u ∈ (ω : M) ^ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M), ∀ z' ∈ (ω : M) ^ (ω : M),
    e (H ‘ u) z = e (H ‘ u) z' → z = z'
  tests : ∀ W ∈ IB p ((ω : M) ^ (ω : M)), ∀ u ∈ (ω : M) ^ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M),
      ∃ k ∈ (ω : M),
    ∀ z' ∈ (ω : M) ^ (ω : M), z' ↾ k = z ↾ k →
      (LII c u (rpair j u (e (H ‘ u) z)) ∈ W ↔ LII c u (rpair j u (e (H ‘ u) z')) ∈ W)
  graphMem : ∀ n ∈ (ω : M), Γ ‘ n ∈ K
  graph : ∀ u ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), y = H ‘ u ↔ ∃ a ∈ (ω : M) ^ (ω : M),
      ∀ n ∈ (ω : M),
    rpair j (rpair j u y) a ∈ Γ ‘ n

/-- Player I wins. -/
def GameI (j C H U lam : M) (e : M → M → M) (x w : M) : Prop := ∃ u ∈ (ω : M) ^ (ω : M),
    ∃ y ∈ (ω : M) ^ (ω : M),
  ∃ z ∈ (ω : M) ^ (ω : M), x = rpair j u y ∧ y = e (H ‘ u) z ∧ ¬ (z ∈ C ↔ Ill U lam w)

lemma gameI_definable (j C H U lam : M) {e : M → M → M} (he : ℒₛₑₜ-function₂ e) :
    ℒₛₑₜ-relation (GameI j C H U lam e) := by unfold GameI; definability

/-- **Theorem `suslin`**, given the embeddings. -/
theorem ADReal.isSuslinAt_of_embeddings (hM : M ⊨ ZF) (hR : ADReal M)
    {j c F q p ρ lam g Z H Γ C : M} {e : M → M → M}
    (h : IsDegSys j c F) (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q) (hqp : q ∈ OD p)
    (hK : IsCutClass (RealOD q)) (hcut : IsCut (RealOD q) ρ lam) (hg : g ∈ lam ^ (ω : M))
    (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n) (hZ : IsLevels j p g Z)
    (hZf : ∃ Y : M, Z ∈ Y ^ (ω : M) ∧ ∀ y ∈ Y, y ∈ RealOD q) (he : KFun₂ (RealOD q) e)
    (hH : IsEmbeddings (RealOD q) j c p H Γ e) (hC : C ⊆ (ω : M) ^ (ω : M)) (hCq : C ∈ RealOD q) :
    IsSuslinAt ((ω : M) ^ (ω : M)) C lam := by
  have hAD := hR.ad hM
  have hDC := hR.dcReal hM
  have hed : ℒₛₑₜ-function₂ e := KDef.definable he
  have hlam := hcut.ord
  have h1 : (1 : M) ∈ (ω : M) := one_mem_ω
  rcases hAD.functional hM h.seq h.inj (GameI j C H ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam e)
      (gameI_definable _ _ _ _ _ hed) with
    ⟨s, hs, hw⟩ | ⟨t, ht, hw⟩
  · -- player I wins
    exfalso
    have hWF : ∀ w ∈ (ω : M) ^ (ω : M), ¬ Ill ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam w ↔
        ∃ z ∈ C, nth j (LI c s w) 1 = e (H ‘ (nth j (LI c s w) 0)) z := fun w hwR => by
      obtain ⟨-, u, hu, y, hy, z, hz, hx, hyz, hne⟩ := hw w hwR
      rw [hx, nth_rpair₀ h.coding hu hy, nth_rpair₁ h.coding hu hy]
      constructor
      · intro hill
        exact ⟨z, by by_contra hzC; exact hne (iff_of_false hzC hill), hyz⟩
      · rintro ⟨z', hz', hyz'⟩ hill
        obtain rfl := hH.inj u hu z hz z' (hC z' hz') (hyz.symm.trans hyz')
        exact hne (iff_of_true hz' hill)
    obtain ⟨Rel, hRel⟩ := separation_exists (((ω : M) ^ (ω : M)) ×ˢ ((ω : M) ^ (ω : M)))
      (fun z => Step ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam (kpair.π₁ z) (kpair.π₂ z)) (by clear * -; definability)
    have hRel' : ∀ y x, ⟨y, x⟩ₖ ∈ Rel ↔ (y ∈ (ω : M) ^ (ω : M) ∧ x ∈ (ω : M) ^ (ω : M)) ∧
        Step ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam y x :=
      fun y x => by rw [hRel]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    have hsub := OD_subset_RealOD q
    obtain ⟨Hs, hHs, hform⟩ := exists_form hK h.coding (hsub hj) hZ hlam hg hcof hZf (hsub hc)
        (hK.real s hs) hCq hC he
      hH.graphMem hH.real hH.graph (fun w hwR => (hw w hwR).1) hWF
    have hwf := step_wf (j := j) (g := g) (Z := Z) (lam := lam)
        hDC (fun v _ ξ η h' => h'.mem_lam hlam hg)
      (fun x hx => (ContFn.nth h.coding zero_mem_ω).mem x hx) hRel'
    obtain ⟨rk, hrk⟩ := exists_rank hwf
    refine no_small_rank (lam := lam) ?_ (fun α hα => hcut.succ_mem hK hM hAD hDC hα) hrk
      (hR.rank_bound hM h hj hF hK hcut hHs (fun y x => ?_) hrk)
      (exists_node_map h.coding hZ hlam hg hcof hDC hRel')
    · exact hlam.transitive _ (hcut.omega_mem hK hM hAD) _ zero_mem_ω
    · rw [hRel']; exact and_congr_right fun ⟨hy, hx⟩ => hform y hy x hx
  · -- player II wins
    refine isSuslinAt_of_tests (u := ⟨j, ⟨g, Z⟩ₖ⟩ₖ) (fun z => LII c t (rpair j t (e (H ‘ t) z)))
        (by clear * - hed; definability)
      (fun z => ?_) fun ξ hξ η hη z hz => ?_
    · refine ⟨fun hzC => ?_, fun ⟨hz, hill⟩ => ?_⟩
      · have hz := hC z hzC
        have hx := rpair_mem h.coding ht (hH.mem t ht z hz)
        refine ⟨hz, ?_⟩
        by_contra hill
        exact (hw _ hx).2 ⟨t, ht, _, hH.mem t ht z hz, z, hz, rfl, rfl, fun h' => hill (h'.1 hzC)⟩
      · have hx := rpair_mem h.coding ht (hH.mem t ht z hz)
        by_contra hzC
        exact (hw _ hx).2 ⟨t, ht, _, hH.mem t ht z hz, z, hz, rfl, rfl, fun h' => hzC (h'.2 hill)⟩
    · obtain ⟨W, hW⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun v => InCode ⟨j, ⟨g, Z⟩ₖ⟩ₖ v ξ η)
        (by clear * -; definability)
      have hWI := inCode_mem_IB hM hR h (OD.subset_of_mem hqp hj) (OD.subset_of_mem hqp hF)
          hZ hlam hg hcof hξ hη hW
      obtain ⟨k, hk, hkz⟩ := hH.tests W hWI t ht z hz
      refine ⟨k, hk, fun z' hz' hzz => ?_⟩
      have := hkz z' hz' hzz
      rw [hW, hW] at this
      have h₁ := (hw _ (rpair_mem h.coding ht (hH.mem t ht z hz))).1
      have h₂ := (hw _ (rpair_mem h.coding ht (hH.mem t ht z' hz'))).1
      simpa only [h₁, h₂, true_and] using this

end ADPlus
