import ADPlus.AnswerFamilies
import ADPlus.EmbeddingCodes

/-!
# Generic perfect sets

`exists_generic_embeddings`: there is an operation `u ↦ H(u)` on the reals such that `emb c (H u)`
is a continuous injective map from the reals to the `u`-generic reals. So for every `W ∈ IB q (ω ^
ω)` the truth of `ans c j u (emb c (H u) z) ∈ W` depends only on a finite part of `z`. The graph
of `H` is the projection of a countable intersection of members of `RealOD q`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The code of an embedding -/

/-- `m` is a code of some `s⌢n` with `s ∈ decSet w n y a`; here `b = ⟨y, a⟩`. -/
def PsiAt (w b m : M) : Prop := ∃ n ∈ (ω : M), ∃ s ∈ finSeq (ω : M),
  m = (kpair.π₁ (kpair.π₂ w)) ‘ (append s n) ∧ s ∈ decSet w n (kpair.π₁ b) (kpair.π₂ b)

instance PsiAt.kdefinable {K : Set M} : KDef₃ K (PsiAt : M → M → M → Prop) := by
  unfold PsiAt; kdefinability

instance PsiAt.definable : ℒₛₑₜ-relation₃[M] PsiAt := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- The real that codes the sequence of the sets `decSet w n y a`. -/
noncomputable def psi (w y a : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ;
  (PsiAt w ⟨y, a⟩ₖ (kpair.π₁ z) ∧ kpair.π₂ z = 1) ∨
    (¬ PsiAt w ⟨y, a⟩ₖ (kpair.π₁ z) ∧ kpair.π₂ z = 0)}

lemma mem_psi_iff {w y a z : M} : z ∈ psi w y a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    ((PsiAt w ⟨y, a⟩ₖ (kpair.π₁ z) ∧ kpair.π₂ z = 1) ∨
      (¬ PsiAt w ⟨y, a⟩ₖ (kpair.π₁ z) ∧ kpair.π₂ z = 0)) := by rw [psi, mem_sep_iff]

instance psi.kdefinable {K : Set M} : KFun₃ K (psi : M → M → M → M) := by
  have : KDef₄ K (fun b w y a : M => ∀ z, z ∈ b ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    ((PsiAt w ⟨y, a⟩ₖ (kpair.π₁ z) ∧ kpair.π₂ z = 1) ∨
      (¬ PsiAt w ⟨y, a⟩ₖ (kpair.π₁ z) ∧ kpair.π₂ z = 0))) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_psi_iff]
  exact Iff.rfl

lemma psi_mem (w y a : M) : psi w y a ∈ (ω : M) ^ (ω : M) := by
  refine mem_function.intro (fun z hz => (mem_psi_iff.1 hz).1) fun m hm => ?_
  by_cases h : PsiAt w ⟨y, a⟩ₖ m
  · refine ⟨1, mem_psi_iff.2 ⟨kpair_mem_iff.2 ⟨hm, one_mem_ω⟩, .inl (by simpa using h)⟩,
      fun v hv => ?_⟩
    rcases (mem_psi_iff.1 hv).2 with h' | h'
    · simpa using h'.2
    · exact absurd h (by simpa using h'.1)
  · refine ⟨0, mem_psi_iff.2 ⟨kpair_mem_iff.2 ⟨hm, zero_mem_ω⟩, .inr (by simpa using h)⟩,
      fun v hv => ?_⟩
    rcases (mem_psi_iff.1 hv).2 with h' | h'
    · exact absurd (by simpa using h'.1) h
    · simpa using h'.2

lemma append_inj {s s' n n' : M} (hs : s ∈ finSeq (ω : M)) (hs' : s' ∈ finSeq (ω : M))
    (hn : n ∈ (ω : M)) (hn' : n' ∈ (ω : M)) (h : append s n = append s' n') : s = s' ∧ n = n' := by
  have h₁ := (fs_dom hs).2; have h₂ := (fs_dom hs').2
  have hd := congrArg domain h
  rw [domain_eq_of_mem_function (append_mem_function h₁ hn),
    domain_eq_of_mem_function (append_mem_function h₂ hn'), succ_inj] at hd
  constructor
  · rw [← append_restrict h₁ hn, h, hd, append_restrict h₂ hn']
  · rw [← append_value h₁ hn, h, hd, append_value h₂ hn']

/-- The real `psi w y a` codes the sets `decSet w n y a`. -/
lemma dset_psi {j c F y a n : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (hn : n ∈ (ω : M)) :
    dset c (psi ⟨j, ⟨c, F⟩ₖ⟩ₖ y a) n = decSet ⟨j, ⟨c, F⟩ₖ⟩ₖ n y a := by
  ext s
  rw [mem_dset_iff]
  have hsub : s ∈ decSet ⟨j, ⟨c, F⟩ₖ⟩ₖ n y a → s ∈ finSeq (ω : M) := fun h => (mem_decSet_iff.1 h).1
  refine ⟨fun ⟨hs, h⟩ => ?_, fun h => ⟨hsub h, ?_⟩⟩
  · have hm := value_mem hc (append_fs hs hn).1
    have := (mem_psi_iff.1 (kpair_value_mem (psi_mem ⟨j, ⟨c, F⟩ₖ⟩ₖ y a) hm)).2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair, h] at this
    obtain ⟨⟨n', hn', s', hs', h₁, h₂⟩, -⟩ := this.resolve_right fun h => one_ne_zero' h.2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := append_inj hs hs' hn hn' 
      (hci _ (append_fs hs hn).1 _ (append_fs hs' hn').1 h₁)
    exact h₂
  · have hs := hsub h
    refine value_eq (psi_mem _ y a) (mem_psi_iff.2 ⟨kpair_mem_iff.2
      ⟨value_mem hc (append_fs hs hn).1, one_mem_ω⟩, .inl ⟨?_, by simp⟩⟩)
    exact ⟨n, hn, s, hs, by simp, by simpa using h⟩

/-! ### Genericity of the branches -/

/-- If `y` is a good point above `u`, then all values of the embedding coded by `psi` are
`u`-generic. -/
theorem IsDegSys.ugen_emb {j c F q B u y z : M} (h : IsDegSys j c F) (hF : F ∈ OD q)
    (hy : y ∈ (ω : M) ^ (ω : M)) (hgood : GoodPt q ⟨j, ⟨c, F⟩ₖ⟩ₖ F B y) (huy : RLe F u y)
    (hz : z ∈ (ω : M) ^ (ω : M)) :
    UGen q u (emb c (psi ⟨j, ⟨c, F⟩ₖ⟩ₖ y (chr F B y)) z) := by
  have hR := reals_mem_OD q
  refine ⟨emb_mem h.seq h.inj hz, fun V hV hdense => ?_⟩
  obtain ⟨e, he, rfl⟩ := huy
  have hkL : KFun₁ (OD q) (rev F e) := by
    have h₁ : KElem (OD q) F := .of_mem hF
    have h₂ : KElem (OD q) e := .of_mem (OD.nat he)
    clear * - h₁ h₂; kdefinability
  -- pull the family back along `F_e`
  obtain ⟨V', hV', hVm⟩ := OD.exists_family (OD.seqs q) hR (fun v s => rev F e v ∈ V ‘ s) (by
    have h₁ : KElem (OD q) V := .of_mem hV.1
    clear * - h₁ hkL; kdefinability)
  obtain ⟨n, hn, hnV⟩ := hgood V' ⟨hV', fun s hs =>
    IB.preimage (h.cont e he) hkL _ (hV.2 s hs) _ (hVm s hs)⟩
  have hiff : ∀ s ∈ finSeq (ω : M), s ∈ dset c (psi ⟨j, ⟨c, F⟩ₖ⟩ₖ y (chr F B y)) n ↔
      rev F e y ∈ V ‘ s := fun s hs => by
    rw [dset_psi h.seq h.inj hn, ← hnV s hs, hVm s hs]; exact and_iff_right hy
  obtain ⟨k, hk, hkD⟩ := emb_meets h.seq h.inj hz hn (H := psi ⟨j, ⟨c, F⟩ₖ⟩ₖ y (chr F B y))
    fun r hr => by
      obtain ⟨t, ht, hrt, hu⟩ := hdense r hr
      exact ⟨t, (hiff t ht).2 hu, ht, hrt⟩
  exact ⟨k, hk, (hiff _ (restrict_mem_finSeq (emb_mem h.seq h.inj hz) hk)).1 hkD⟩

end ADPlus
