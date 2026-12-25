import ADPlus.GenericBranches

/-!
# The operation `H` and its graph

`exists_generic_embeddings`, the main result on generic perfect sets.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The graph -/

/-- The part of the graph condition for the index `e` and the number `m`: here
`v = (u ⊕ y) ⊕ a`, `Y = LII c t u`, and the digit `a(e)` is the value of the characteristic function
of the trace of `B` at `Y`, provided that `F_e(Y)₀(0) = m`. The set `C` is `B_m`. -/
def GraphAt (w t C e m v : M) : Prop :=
  ((nth (kpair.π₁ w) v 1) ‘ e = 1 ∨ (nth (kpair.π₁ w) v 1) ‘ e = 0) ∧
    ((nth (kpair.π₁ w) (rev (kpair.π₂ (kpair.π₂ w)) e (LII (kpair.π₁ (kpair.π₂ w)) t
        (nth (kpair.π₁ w) (nth (kpair.π₁ w) v 0) 0))) 0) ‘ 0 = m →
      ((nth (kpair.π₁ w) v 1) ‘ e = 1 ↔ nth (kpair.π₁ w) (rev (kpair.π₂ (kpair.π₂ w)) e
        (LII (kpair.π₁ (kpair.π₂ w)) t (nth (kpair.π₁ w) (nth (kpair.π₁ w) v 0) 0))) 1 ∈ C))

/-- The condition `y = psi w Y a`. -/
def GraphEq (w t v : M) : Prop := nth (kpair.π₁ w) (nth (kpair.π₁ w) v 0) 1 =
  psi w (LII (kpair.π₁ (kpair.π₂ w)) t (nth (kpair.π₁ w) (nth (kpair.π₁ w) v 0) 0))
    (nth (kpair.π₁ w) v 1)

instance GraphEq.kdefinable {K : Set M} : KDef₃ K (GraphEq : M → M → M → Prop) := by
  unfold GraphEq; kdefinability

lemma GraphAt.kdef {K : Set M} {w t : M} (hw : KElem K w) (ht : KElem K t) :
    KDef₄ K (GraphAt w t) := by
  have h₁ : KFun₂ K (fun e v : M => rev (kpair.π₂ (kpair.π₂ w)) e (LII (kpair.π₁ (kpair.π₂ w)) t
    (nth (kpair.π₁ w) (nth (kpair.π₁ w) v 0) 0))) := by kdefinability
  have : ∀ P : M → M → M, KFun₂ K P → KDef₄ K (fun C e m v =>
      ((nth (kpair.π₁ w) v 1) ‘ e = 1 ∨ (nth (kpair.π₁ w) v 1) ‘ e = 0) ∧
        ((nth (kpair.π₁ w) (P e v) 0) ‘ 0 = m →
          ((nth (kpair.π₁ w) v 1) ‘ e = 1 ↔ nth (kpair.π₁ w) (P e v) 1 ∈ C))) := by
    intro P hP; kdefinability
  exact this _ h₁

/-- The sets `Γ(n)`: for `n = j(e)(m)` the conditions `GraphEq` and `GraphAt` for `e` and `m`. -/
lemma exists_graphSets {j c F q t Bs : M} (hjc : IsCoding j) (hj : j ∈ OD q) (hc : c ∈ OD q)
    (hF : F ∈ OD q) (ht : t ∈ (ω : M) ^ (ω : M))
    (hBs : ∀ n ∈ (ω : M), Bs ‘ n ∈ RealOD q) : ∃ Γ : M,
      (∀ n ∈ (ω : M), Γ ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Γ ‘ n ∈ RealOD q) ∧
      ∀ n ∈ (ω : M), ∀ v, v ∈ Γ ‘ n ↔ v ∈ (ω : M) ^ (ω : M) ∧ GraphEq ⟨j, ⟨c, F⟩ₖ⟩ₖ t v ∧
        ∀ e ∈ (ω : M), ∀ m ∈ (ω : M), n = (j ‘ e) ‘ m → GraphAt ⟨j, ⟨c, F⟩ₖ⟩ₖ t (Bs ‘ m) e m v := by
  have hK := RealOD.isDefClosed hjc hj
  have hs := OD_subset_RealOD q
  have hw : (⟨j, ⟨c, F⟩ₖ⟩ₖ : M) ∈ RealOD q :=
    hs ((OD.isDefClosed q).kpair_mem hj ((OD.isDefClosed q).kpair_mem hc hF))
  generalize (⟨j, ⟨c, F⟩ₖ⟩ₖ : M) = w at hw ⊢
  have htK : t ∈ RealOD q := ⟨t, ht, (of_kpair_OD (self_mem_OD (⟨q, t⟩ₖ : M))).2⟩
  -- all parameters are elements of `M`, so the sequence exists
  obtain ⟨Γ, -, hΓ⟩ := OD.exists_family (p := ⟨⟨j, w⟩ₖ, ⟨t, Bs⟩ₖ⟩ₖ) (OD.omega _) (reals_mem_OD _)
    (fun v n => GraphEq w t v ∧ ∀ e ∈ (ω : M), ∀ m ∈ (ω : M), n = (j ‘ e) ‘ m →
      GraphAt w t (Bs ‘ m) e m v) (by
      obtain ⟨h₁, h₂⟩ := of_kpair_OD (self_mem_OD (⟨⟨j, w⟩ₖ, ⟨t, Bs⟩ₖ⟩ₖ : M))
      obtain ⟨hj', hw'⟩ := of_kpair_OD h₁
      obtain ⟨ht', hB'⟩ := of_kpair_OD h₂
      generalize OD (⟨⟨j, w⟩ₖ, ⟨t, Bs⟩ₖ⟩ₖ : M) = K at hj' hw' ht' hB'
      have hj' := KElem.of_mem hj'; have hw' := KElem.of_mem hw'
      have ht' := KElem.of_mem ht'; have hB' := KElem.of_mem hB'
      have h₁ := GraphAt.kdef hw' ht'
      generalize GraphAt w t = P at h₁ ⊢
      clear * - hj' hw' ht' hB' h₁; kdefinability)
  refine ⟨Γ, fun n hn => ⟨fun v hv => ((hΓ n hn v).1 hv).1, ?_⟩, hΓ⟩
  have hkw : KElem (RealOD q) w := .of_mem hw
  have hkt : KElem (RealOD q) t := .of_mem htK
  have hR : (ω : M) ^ (ω : M) ∈ RealOD q := hs (reals_mem_OD q)
  by_cases hex : ∃ e ∈ (ω : M), ∃ m ∈ (ω : M), n = (j ‘ e) ‘ m
  · obtain ⟨e, he, m, hm, rfl⟩ := hex
    obtain ⟨A, hA, hAm⟩ := hK.sep_mem (A := (ω : M) ^ (ω : M))
      (P := fun v => GraphEq w t v ∧ GraphAt w t (Bs ‘ m) e m v) (by
        have h₁ := GraphAt.kdef hkw hkt
        have h₂ : KElem (RealOD q) (Bs ‘ m) := .of_mem (hBs m hm)
        have h₃ : KElem (RealOD q) e := .of_mem (hs (OD.nat he))
        have h₄ : KElem (RealOD q) m := .of_mem (hs (OD.nat hm))
        generalize Bs ‘ m = C at h₂ ⊢
        generalize GraphAt w t = P at h₁ ⊢
        clear * - hkw hkt h₁ h₂ h₃ h₄; kdefinability) hR
    have : Γ ‘ ((j ‘ e) ‘ m) = A := by
      ext v
      rw [hΓ _ hn, hAm]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h e he m hm rfl, ?_⟩
      rintro h e' he' m' hm' heq
      obtain ⟨rfl, rfl⟩ := hjc.2 e he e' he' m hm m' hm' heq
      exact h
    rw [this]; exact hA
  · obtain ⟨A, hA, hAm⟩ := hK.sep_mem (A := (ω : M) ^ (ω : M)) (P := fun v => GraphEq w t v)
      (by clear * - hkw hkt; kdefinability) hR
    have : Γ ‘ n = A := by
      ext v
      rw [hΓ _ hn, hAm]
      exact and_congr_right fun _ => and_iff_left fun e he m hm h => absurd ⟨e, he, m, hm, h⟩ hex
    rw [this]; exact hA

/-! ### The main theorem -/

/-- **Generic perfect sets.** Let `B_n ∈ RealOD q` be sets of reals whose join `B` is not in
`RealOD q`. There is an operation `H` on the reals such that each `emb c (H u)` is a continuous
injective map on the reals, along which every member of `IB q (ω ^ ω)` is decided by finite parts
for the answer of the strategy `u` to the play `u ⊕ emb c (H u) z`. The graph of `H` is the
projection of a countable intersection of sets in `RealOD q`. -/
theorem exists_generic_embeddings (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {j c F q Bs B : M}
    (h : IsDegSys j c F) (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q)
    (hBs : ∀ n ∈ (ω : M), Bs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Bs ‘ n ∈ RealOD q)
    (hB : ∀ x, x ∈ B ↔ x ∈ (ω : M) ^ (ω : M) ∧ nth j x 1 ∈ Bs ‘ ((nth j x 0) ‘ 0))
    (hBq : B ∉ RealOD q) :
    ∃ H Γ : M, (∀ u ∈ (ω : M) ^ (ω : M), H ‘ u ∈ (ω : M) ^ (ω : M)) ∧
      (∀ u ∈ (ω : M) ^ (ω : M), ContFn (emb c (H ‘ u)) ∧ ∀ z ∈ (ω : M) ^ (ω : M),
        ∀ z' ∈ (ω : M) ^ (ω : M), emb c (H ‘ u) z = emb c (H ‘ u) z' → z = z') ∧
      (∀ W ∈ IB q ((ω : M) ^ (ω : M)), ∀ u ∈ (ω : M) ^ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M),
        ∃ k ∈ (ω : M), ∀ z' ∈ (ω : M) ^ (ω : M), z' ↾ k = z ↾ k →
          (LII c u (rpair j u (emb c (H ‘ u) z)) ∈ W ↔
            LII c u (rpair j u (emb c (H ‘ u) z')) ∈ W)) ∧
      (∀ n ∈ (ω : M), Γ ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Γ ‘ n ∈ RealOD q) ∧
      ∀ u ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), y = H ‘ u ↔
        ∃ a ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), rpair j (rpair j u y) a ∈ Γ ‘ n := by
  have hBR : B ⊆ (ω : M) ^ (ω : M) := fun x hx => ((hB x).1 hx).1
  obtain ⟨t, ht, hpt⟩ := h.exists_pointed hM hAD _ (by
    have h₁ := kelem_univ q; have h₂ := kelem_univ (⟨j, ⟨c, F⟩ₖ⟩ₖ : M)
    have h₃ := kelem_univ F; have h₄ := kelem_univ B
    generalize (⟨j, ⟨c, F⟩ₖ⟩ₖ : M) = w at h₂ ⊢
    refine KDef.definable (K := Set.univ) (k := 1) ?_
    unfold GoodPt; clear * - h₁ h₂ h₃ h₄; kdefinability)
    (h.exists_good hM hAD hDC hj hc hF hBR hBq)
  obtain ⟨H, hH, hHv⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun u => psi ⟨j, ⟨c, F⟩ₖ⟩ₖ (LII c t u) (chr F B (LII c t u))) (by
      have h₁ := kelem_univ (⟨j, ⟨c, F⟩ₖ⟩ₖ : M); have h₂ := kelem_univ c; have h₃ := kelem_univ t
      have h₄ := kelem_univ F; have h₅ := kelem_univ B
      generalize (⟨j, ⟨c, F⟩ₖ⟩ₖ : M) = w at h₁ ⊢
      refine KDef.definable (K := Set.univ) (k := 2) ?_
      clear * - h₁ h₂ h₃ h₄ h₅; kdefinability) fun u _ => psi_mem _ _ _
  have hHv : ∀ u ∈ (ω : M) ^ (ω : M), H ‘ u =
      psi ⟨j, ⟨c, F⟩ₖ⟩ₖ (LII c t u) (chr F B (LII c t u)) := fun u hu =>
    value_eq hH ((hHv _ _).2 ⟨hu, rfl⟩)
  obtain ⟨Γ, hΓ, hΓm⟩ := exists_graphSets h.coding hj hc hF ht fun n hn => (hBs n hn).2
  refine ⟨H, Γ, fun u hu => value_mem hH hu, fun u _ => ⟨emb_contFn h.seq h.inj _,
    fun z hz z' hz' => emb_inj h.seq h.inj hz hz'⟩, fun W hW u hu z hz => ?_, hΓ,
    fun u hu y hy => ?_⟩
  · -- decide `W` along the generic real `emb c (H u) z`
    obtain ⟨G, -, hG⟩ := exists_ansDec h.seq h.coding hc hj W hW
    obtain ⟨hYR, hYg, hYu⟩ := hpt u hu
    have hgen : ∀ z ∈ (ω : M) ^ (ω : M), UGen q u (emb c (H ‘ u) z) := fun z hz => by
      rw [hHv u hu]; exact h.ugen_emb hF hYR hYg hYu hz
    obtain ⟨k, hk, hkG⟩ := hG.meets hu (hgen z hz)
    obtain ⟨l, hl, hle⟩ := (emb_contFn h.seq h.inj (H ‘ u)).finite
      (by clear * -; definability) hz k hk
    refine ⟨l, hl, fun z' hz' e => ?_⟩
    rcases hkG with hkG | hkG
    · exact iff_of_true (hG.sound₁ u hu _ (hgen z hz) k hk hkG)
        (hG.sound₁ u hu _ (hgen z' hz') k hk (by rw [hle z' hz' e]; exact hkG))
    · exact iff_of_false (hG.sound₂ u hu _ (hgen z hz) k hk hkG)
        (hG.sound₂ u hu _ (hgen z' hz') k hk (by rw [hle z' hz' e]; exact hkG))
  · -- the graph of `H`
    have hjc := h.coding
    have hYR := (hpt u hu).1
    have huy := rpair_mem hjc hu hy
    have hdig : ∀ e ∈ (ω : M), rev F e (LII c t u) ∈ B ↔ nth j (rev F e (LII c t u)) 1 ∈
        Bs ‘ ((nth j (rev F e (LII c t u)) 0) ‘ 0) := fun e he =>
      (hB _).trans (and_iff_right (h.rev_mem he hYR))
    rw [hHv u hu]
    constructor
    · intro hyH
      have ha := chr_mem F B (LII c t u)
      refine ⟨_, ha, fun n hn => (hΓm n hn _).2 ⟨rpair_mem hjc huy ha, ?_, fun e he m hm _ => ?_⟩⟩
      · simpa only [GraphEq, kpair.π₁_kpair, kpair.π₂_kpair, nth_rpair₀ hjc huy ha,
          nth_rpair₁ hjc huy ha, nth_rpair₀ hjc hu hy, nth_rpair₁ hjc hu hy] using hyH
      · obtain ⟨h₁, h₂⟩ := (chr_iff ha).1 rfl e he
        simp only [GraphAt, kpair.π₁_kpair, kpair.π₂_kpair, nth_rpair₀ hjc huy ha,
          nth_rpair₁ hjc huy ha, nth_rpair₀ hjc hu hy]
        refine ⟨h₁, fun hm' => ?_⟩
        rw [h₂, hdig e he, hm']
    · rintro ⟨a, ha, haΓ⟩
      have hall := fun n hn => ((hΓm n hn _).1 (haΓ n hn)).2
      simp only [GraphEq, GraphAt, kpair.π₁_kpair, kpair.π₂_kpair, nth_rpair₀ hjc huy ha,
        nth_rpair₁ hjc huy ha, nth_rpair₀ hjc hu hy, nth_rpair₁ hjc hu hy] at hall
      have hachr : a = chr F B (LII c t u) := (chr_iff ha).2 fun e he => by
        have hm : (nth j (rev F e (LII c t u)) 0) ‘ 0 ∈ (ω : M) :=
          value_mem (nth_mem hjc (h.rev_mem he hYR) zero_mem_ω) zero_mem_ω
        obtain ⟨h₁, h₂⟩ := (hall _ (value_mem (value_mem hjc.1 he) hm)).2 e he _ hm rfl
        exact ⟨h₁, (h₂ rfl).trans (hdig e he).symm⟩
      rw [← hachr]; exact (hall 0 zero_mem_ω).1

end ADPlus
