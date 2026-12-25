import ADPlus.Theta

/-!
# Checks of the definitions

Facts that confirm the definitions of determinacy, dependent choice and Wadge rank: the players
cannot both have winning strategies, `DC` gives chains with a prescribed first term, and `∅` has
Wadge rank `0`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

theorem not_both_win (hM : M ⊨ ZF) {X A σ τ : M} (hσ : IsStrategy σ X) (hτ : IsStrategy τ X)
    (h₁ : ∀ p, IsPlay p X → FollowsI σ p → p ε A)
    (h₂ : ∀ p, IsPlay p X → FollowsII τ p → ¬ p ε A) : False := by
  classical
  have : Nonempty M := ⟨X⟩
  have := ToFoundation.models_ZF hM
  have hσ' := isStrategy_iff.1 hσ
  have hτ' := isStrategy_iff.1 hτ
  let r : M → M := fun s => if domain s ∈ (evens : M) then σ ‘ s else τ ‘ s
  have hr : ℒₛₑₜ-function₁ r := by
    change ℒₛₑₜ-relation (fun y s : M => y = r s)
    simp only [r, eq_ite_iff]; definability
  obtain ⟨G, hG, hGr⟩ := exists_graph (X := finSeq X) (Y := X) r hr fun s hs => by
    simp only [r]; split_ifs
    · exact value_mem hσ' hs
    · exact value_mem hτ' hs
  obtain ⟨p, hp, h⟩ := exists_play_following hG
  have key : ∀ n ∈ (ω : M), p ↾ n ∈ finSeq X ∧ p ‘ n = r (p ↾ n) := fun n hn =>
    ⟨(h n hn).1, by rw [(h n hn).2, value_eq hG ((hGr _ _).2 ⟨(h n hn).1, rfl⟩)]⟩
  refine h₂ p (isPlay_iff.2 hp) (fun w n hw hn ho => ?_)
    (h₁ p (isPlay_iff.2 hp) fun w n hw hn he => ?_) <;>
  · obtain rfl := isOmega_iff.1 hw
    obtain ⟨hf, hv⟩ := key n hn
    first
    | (simp only [r, domain_restrict_of_play hp hn, mem_evens_iff, ho, ite_false] at hv
       exact followsAt_iff.2 ⟨_, hv ▸ kpair_value_mem hτ' hf, kpair_value_mem hp hn⟩)
    | (simp only [r, domain_restrict_of_play hp hn, mem_evens_iff, he, ite_true] at hv
       exact followsAt_iff.2 ⟨_, hv ▸ kpair_value_mem hσ' hf, kpair_value_mem hp hn⟩)

theorem DC.exists_chain_from [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (h : DC M) {X E a : M} (ha : a ∈ X)
    (hser0 : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ E) :
    ∃ f ∈ X ^ (ω : M), f ‘ 0 = a ∧ ∀ n ∈ (ω : M), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ E := by
  obtain ⟨Y, hY⟩ := separation_exists (finSeq X) (fun s => 0 ∈ domain s ∧ s ‘ 0 = a ∧
    ∀ i, succ i ∈ domain s → ⟨s ‘ i, s ‘ (succ i)⟩ₖ ∈ E) (by definability)
  obtain ⟨F, hF⟩ := separation_exists (Y ×ˢ Y) (fun p => ∃ s t, p = ⟨s, t⟩ₖ ∧
    domain t = succ (domain s) ∧ t ↾ (domain s) = s) (by clear * -; definability)
  have hF' : ∀ s t, ⟨s, t⟩ₖ ∈ F ↔ (s ∈ Y ∧ t ∈ Y) ∧ domain t = succ (domain s) ∧
      t ↾ (domain s) = s := fun s t => by
    rw [hF, kpair_mem_iff]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨s, t, rfl, h⟩⟩
    rintro ⟨s', t', h, h'⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact h'
  have h0s : ∀ d ∈ (ω : M), (0 : M) ∈ succ d := by
    apply naturalNumber_induction
    · definability
    · exact mem_succ_self _
    · intro n _ ih; exact mem_succ_iff.2 (.inr ih)
  -- one-term sequence
  have he : (∅ : M) ∈ X ^ (0 : M) := by
    have := (mem_finSeq_iff'.1 (empty_mem_finSeq X)).2
    simpa [zero_def] using this
  have hne : ∃ s, s ∈ Y := by
    have h1 := append_mem_function he ha
    refine ⟨append ∅ a, (hY _).2 ⟨mem_finSeq_iff.2 ⟨_, ω_succ_closed zero_mem_ω, h1⟩, ?_, ?_, ?_⟩⟩
    · rw [domain_eq_of_mem_function h1]; exact mem_succ_self _
    · exact append_value he ha
    · intro i hi
      rw [domain_eq_of_mem_function h1] at hi
      rcases mem_succ_iff.1 hi with h | h
      · exact absurd (h ▸ mem_succ_self i) (by simp [zero_def])
      · exact absurd h (by simp [zero_def])
  have hser : ∀ s ∈ Y, ∃ t ∈ Y, ⟨s, t⟩ₖ ∈ F := by
    intro s hsY
    obtain ⟨hsf, h0, hsa, hsE⟩ := (hY s).1 hsY
    obtain ⟨hdω, hsX⟩ := mem_finSeq_iff'.1 hsf
    obtain ⟨m, hm, hdm⟩ : ∃ m ∈ (ω : M), domain s = succ m := by
      have : ∀ d ∈ (ω : M), 0 ∈ d → ∃ m ∈ (ω : M), d = succ m := by
        apply naturalNumber_induction
        · definability
        · intro h; exact absurd h (by simp [zero_def])
        · intro n hn _ _; exact ⟨n, hn, rfl⟩
      exact this _ hdω h0
    have hmd : m ∈ domain s := hdm ▸ mem_succ_self m
    obtain ⟨y, hy, hyE⟩ := hser0 (s ‘ m) (value_mem hsX hmd)
    have ht := append_mem_function hsX hy
    have hdt := domain_eq_of_mem_function ht
    have hr := append_restrict hsX hy
    have hval : ∀ i ∈ domain s, (append s y) ‘ i = s ‘ i := fun i hi => by
      conv_rhs => rw [← hr]
      exact (value_restrict' ht (fun z hz => mem_succ_iff.2 (.inr hz)) hi).symm
    have htY : append s y ∈ Y := by
      refine (hY _).2 ⟨mem_finSeq_iff.2 ⟨_, ω_succ_closed hdω, ht⟩, ?_, ?_, ?_⟩
      · rw [hdt]; exact mem_succ_iff.2 (.inr h0)
      · rw [hval 0 h0, hsa]
      · intro i hi
        rw [hdt] at hi
        rcases mem_succ_iff.1 hi with h | h
        · have him : i = m := succ_inj.1 (h.trans hdm)
          subst him
          rw [h, append_value hsX hy, hval _ hmd]; exact hyE
        · have hi' : i ∈ domain s := (IsOrdinal.nat hdω).transitive _ h _ (mem_succ_self i)
          rw [hval _ h, hval _ hi']; exact hsE i h
    exact ⟨_, htY, (hF' _ _).2 ⟨⟨hsY, htY⟩, hdt, hr⟩⟩
  obtain ⟨w, c, hw, hc, hch⟩ := h Y F hne fun s hs => by
    obtain ⟨t, ht, h⟩ := hser s hs; exact ⟨t, ht, app_iff.2 h⟩
  obtain rfl := isOmega_iff.1 hw
  have hc' := isFunc_iff.1 hc
  have hcF : ∀ n ∈ (ω : M), ⟨c ‘ n, c ‘ (succ n)⟩ₖ ∈ F := fun n hn => app_iff.1
    (hch n (succ n) _ _ hn (isSucc_iff.2 rfl) (app_iff.2 (kpair_value_mem hc' hn))
      (app_iff.2 (kpair_value_mem hc' (ω_succ_closed hn))))
  have hcY : ∀ n ∈ (ω : M), c ‘ n ∈ Y := fun n hn => value_mem hc' hn
  have hlen : ∀ n ∈ (ω : M), n ∈ domain (c ‘ n) := by
    apply naturalNumber_induction
    · clear * -; definability
    · exact ((hY _).1 (hcY 0 zero_mem_ω)).2.1
    · intro n hn ih
      rw [((hF' _ _).1 (hcF n hn)).2.1]
      have hd := (mem_finSeq_iff'.1 ((hY _).1 (hcY n hn)).1).1
      have ho : IsOrdinal (domain (c ‘ n)) := IsOrdinal.nat hd
      have hno : IsOrdinal n := IsOrdinal.nat hn
      generalize domain (c ‘ n) = d at ih hd ho ⊢
      rcases IsOrdinal.mem_trichotomy (α := succ n) (β := succ d) with h | h | h
      · exact h
      · rw [succ_inj.1 h] at ih; exact absurd ih (mem_irrefl _)
      · rcases mem_succ_iff.1 h with h | h
        · rw [← h] at ih; exact absurd ih (mem_asymm (mem_succ_self d))
        · exact absurd ih (mem_asymm (hno.transitive _ h _ (mem_succ_self d)))
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M)) (Y := X) (fun n => (c ‘ n) ‘ n)
    (by clear * -; definability) fun n hn =>
      value_mem (mem_finSeq_iff'.1 ((hY _).1 (hcY n hn)).1).2 (hlen n hn)
  have hfv : ∀ n ∈ (ω : M), f ‘ n = (c ‘ n) ‘ n := fun n hn =>
    value_eq hf ((hfr _ _).2 ⟨hn, rfl⟩)
  refine ⟨f, hf, by rw [hfv 0 zero_mem_ω]; exact ((hY _).1 (hcY 0 zero_mem_ω)).2.2.1, fun n hn =>
      ?_⟩
  have hn' := ω_succ_closed hn
  rw [hfv n hn, hfv _ hn']
  obtain ⟨-, hd, hr⟩ := (hF' _ _).1 (hcF n hn)
  obtain ⟨htf, -, -, hE⟩ := (hY _).1 (hcY _ hn')
  have := hE n (hlen _ hn')
  rwa [← value_restrict' (mem_finSeq_iff'.1 htf).2 (hd ▸ fun z hz => mem_succ_iff.2 (.inr hz))
    (hlen n hn), hr] at this

theorem isWadgeRank_empty (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R e : M} (hR : IsReals R)
    (he : IsEmp e) : IsWadgeRank R e e := by
  obtain ⟨ρ, hρ⟩ := hAD.exists_wadgeRank hM hDC hR
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  have hρ' := hρ
  obtain ⟨⟨P, Y, hP, hf⟩, h⟩ := hρ
  obtain ⟨α, hα, -⟩ := hf.2 e ((hP e).2 fun x hx => (he x hx).elim)
  suffices hh : α = e from ⟨ρ, hρ', hh ▸ hα⟩
  obtain rfl := isEmp_iff.1 he
  refine isEmp_iff.1 fun ξ hξ => ?_
  obtain ⟨C, β, ⟨f, hfR, hc, hC⟩, hn, -⟩ := ((h _ _ hα).2 ξ).1 hξ
  have : C = (∅ : M) := isEmp_iff.1 fun x hx => by
    obtain ⟨-, y, -, hy⟩ := (hC x).1 hx; exact he y hy
  exact hn (this ▸ ⟨f, hfR, hc, this ▸ hC⟩)

end ADPlus
