import ADPlus.SaturatedTruth
import ADPlus.SplittingUltrafilter
import ADPlus.ForcedAnswers

/-!
# Generic reals that code an enumeration

Let `p = ⟨q, x⟩`, and let `U` be split by all reals outside `OD p`. If the characteristic function
`z = chr F B x` of the trace of `B` at `x` is not in `OD p`, then for every set `D` of natural
numbers there is a generic real `g` such that `g(k) ∈ pat c z` iff `k ∈ D` (`exists_gen`). For a
suitable `D` all sets `{s : x ⊕ g ∈ V(s)}`, where `V` is a family, can be computed from `y = x ⊕
g` and the trace of `B` at `y`; they are the sets `decSet j c F n y a`, `n ∈ ω` (`exists_good`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Enumerations -/

lemma exists_enumerates_of_isEnum {A : M} (h : ∃ e : M, IsEnum e A) (hne : ∃ a, a ∈ A) :
    ∃ e : M, Enumerates e A := by
  obtain ⟨e, he, hes⟩ := h
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, hf, hfv⟩ := exists_fun_of_rel (X := (ω : M)) (fun n b => b ∈ A ∧ ⟨n, b⟩ₖ ∈ e)
    (by clear * -; definability) ha (fun _ _ _ h => h.1) fun _ _ _ _ h h' => he _ _ _ h.2 h'.2
  exact ⟨f, hf, fun b hb => by
    obtain ⟨n, hn, h⟩ := hes b hb; exact ⟨n, hn, hfv n hn b ⟨hb, h⟩⟩⟩

/-- The subsets in `OD p` of a countable set, with a definable property, are countable. -/
lemma IsDegSys.exists_enum_OD {j c F p A : M} (h : IsDegSys j c F) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hA : A ∈ OD p) (hAe : ∃ e : M, IsEnum e A) (hAne : ∃ a, a ∈ A) (P : M → Prop)
    (hP : KDef₁ (OD p) P) (hne : ∃ N ∈ OD p, N ⊆ A ∧ P N) :
    ∃ e : M, ∀ N, (∃ n ∈ (ω : M), e ‘ n = N) ↔ N ∈ OD p ∧ N ⊆ A ∧ P N := by
  obtain ⟨Z, hZ, hZm⟩ := (OD.isDefClosed p).sep_mem (A := ℘ A) (P := fun N => N ∈ OD p ∧ P N) (by
    have : KElem (OD p) p := .of_mem (self_mem_OD p)
    clear * - this hP; kdefinability) (OD.fun₁ power inferInstance hA)
  obtain ⟨e₀, he₀⟩ := exists_enumerates_of_isEnum hAe hAne
  obtain ⟨N₀, h₁, h₂, h₃⟩ := hne
  obtain ⟨e, he⟩ := h.exists_enumerates_of_wo hM hAD hDC he₀
    (fun N hN => mem_power_iff.1 ((hZm N).1 hN).1) (OD.wo fun N hN => ((hZm N).1 hN).2.1)
    ⟨N₀, (hZm N₀).2 ⟨mem_power_iff.2 h₂, h₁, h₃⟩⟩
  refine ⟨e, fun N => ⟨?_, fun ⟨h₁, h₂, h₃⟩ =>
    he.2 N ((hZm N).2 ⟨mem_power_iff.2 h₂, h₁, h₃⟩)⟩⟩
  rintro ⟨n, hn, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := (hZm _).1 (value_mem he.1 hn)
  exact ⟨h₂, mem_power_iff.1 h₁, h₃⟩

/-! ### The generic real -/

theorem IsDegSys.exists_gen {j c F p U z : M} (h : IsDegSys j c F) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hU : IsUF p U)
    (hz : ∀ a ∈ U, (∃ i ∈ a, i ∈ pat c z) ∧ ∃ i ∈ a, i ∉ pat c z) (D : M) :
    ∃ g, Gen p U g ∧ ∀ k ∈ (ω : M), g ‘ k ∈ pat c z ↔ k ∈ D := by
  have hS := OD.seqs p
  have hSω : finSeq (ω : M) ×ˢ (ω : M) ∈ OD p := (OD.isDefClosed p).prod_mem hS (OD.omega p)
  have hkU : KElem (OD p) U := .of_mem hU.mem
  obtain ⟨e, he⟩ := h.exists_enum_OD hM hAD hDC hSω
    (exists_isEnum_prod exists_enumeration ⟨_, isEnum_omega⟩)
    ⟨_, kpair_mem_iff.2 ⟨empty_mem_finSeq _, zero_mem_ω⟩⟩
    (fun N => ∀ s ∈ finSeq (ω : M), ∃ a ∈ U, ∀ i ∈ a, ⟨s, i⟩ₖ ∈ N)
    (by clear * - hkU; kdefinability) ⟨_, hSω, subset_refl _, fun s hs => ⟨ω, hU.omega, fun i hi =>
      kpair_mem_iff.2 ⟨hs, hi⟩⟩⟩
  -- finitely many conditions are satisfied by almost all numbers
  have hfin : ∀ s ∈ finSeq (ω : M), ∀ n ∈ (ω : M), ∃ a ∈ U, ∀ i ∈ a, ∀ m ∈ n, ⟨s, i⟩ₖ ∈ e ‘ m := by
    intro s hs
    apply naturalNumber_induction
    · clear * -; definability
    · exact ⟨ω, hU.omega, fun i _ m hm => absurd hm not_mem_empty⟩
    · rintro n hn ⟨a, ha, h₁⟩
      obtain ⟨b, hb, h₂⟩ := ((he _).1 ⟨n, hn, rfl⟩).2.2 s hs
      refine ⟨_, hU.inter a ha b hb, fun i hi m hm => ?_⟩
      obtain ⟨hia, hib⟩ := mem_inter_iff.1 hi
      rcases mem_succ_iff.1 hm with rfl | hm
      exacts [h₂ i hib, h₁ i hia m hm]
  have hid := identity_mem_function (ω : M)
  obtain ⟨G, hG, hGv⟩ := exists_select (X := finSeq (ω : M)) (A := (ω : M)) hid
    (fun s hs t ht h => by rwa [identity_value hs, identity_value ht] at h)
    (fun s i => (∀ m ∈ succ (domain s), ⟨s, i⟩ₖ ∈ e ‘ m) ∧ (i ∈ pat c z ↔ domain s ∈ D))
    (by clear * -; definability) fun s hs => by
      obtain ⟨a, ha, h₁⟩ := hfin s hs _ (ω_succ_closed (fs_dom hs).1)
      obtain ⟨⟨i, hi, hip⟩, i', hi', hip'⟩ := hz a ha
      by_cases hd : domain s ∈ D
      · exact ⟨i, hU.sub a ha i hi, h₁ i hi, iff_of_true hip hd⟩
      · exact ⟨i', hU.sub a ha i' hi', h₁ i' hi', iff_of_false hip' hd⟩
  obtain ⟨g, hg, hgv⟩ := exists_rec_function (fun s => G ‘ s) (by clear * -; definability)
    fun s hs => value_mem hG hs
  have hkey : ∀ k ∈ (ω : M), (∀ m ∈ succ k, ⟨g ↾ k, g ‘ k⟩ₖ ∈ e ‘ m) ∧ (g ‘ k ∈ pat c z ↔ k ∈ D) :=
    fun k hk => by
      have := hGv _ (restrict_mem_finSeq hg hk)
      rwa [← hgv k hk, domain_restrict_of_play hg hk] at this
  refine ⟨g, ⟨hg, fun N hN hNU => ?_⟩, fun k hk => (hkey k hk).2⟩
  obtain ⟨n, hn, hnN⟩ := (he (N ∩ (finSeq (ω : M) ×ˢ (ω : M)))).2
    ⟨(OD.isDefClosed p).inter_mem hN hSω, fun i hi => (mem_inter_iff.1 hi).2, fun s hs => by
      obtain ⟨a, ha, h'⟩ := hNU s hs
      exact ⟨a, ha, fun i hi => mem_inter_iff.2 ⟨h' i hi, kpair_mem_iff.2 ⟨hs, hU.sub a ha i hi⟩⟩⟩⟩
  refine ⟨n, hn, fun k hk hnk => ?_⟩
  have : n ∈ succ k := by
    have := IsOrdinal.nat hn; have := IsOrdinal.nat hk
    rcases IsOrdinal.subset_iff.1 hnk with rfl | h
    exacts [mem_succ_self _, mem_succ_iff.2 (.inr h)]
  have := (hkey k hk).1 n this
  rw [hnN] at this
  exact (mem_inter_iff.1 this).1

end ADPlus
