import ADPlus.ClosedSets
import ADPlus.Degrees
import ADPlus.OrdinalDefinability

/-!
# Solovay's normal measure on countable sets of reals

Fix a degree system `(F_e)`. A *countable closed set* (`IsCSet`) is a nonempty countable set `s` of
reals that is closed under all `F_e` and under pairing. A property holds for *almost all* `s`
(`Alm`) if for some function `S` from finite sequences of reals to reals it holds for all countable
closed sets that are closed under `S`.

Under `AD_ℝ`, `Alm` is an ultrafilter (`ADReal.alm_or`) and it is normal (`ADReal.alm_normal`): if
for every real `r` the property `P(s, r)` holds for almost all `s`, then for almost all `s` it holds
for all `r ∈ s`. Both facts are proved by one game with real moves, so no choice of strategies is
needed. Consequences are countable completeness (`ADReal.alm_nat`) and the existence of constant
values (`ADReal.alm_const`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A countable set of reals closed under the degree system and pairing. -/
structure IsCSet (j F s : M) : Prop where
  sub : s ⊆ (ω : M) ^ (ω : M)
  enum : ∃ e : M, Enumerates e s
  rev : ∀ x ∈ s, ∀ e ∈ (ω : M), rev F e x ∈ s
  pair : ∀ x ∈ s, ∀ y ∈ s, rpair j x y ∈ s

/-- `s` is closed under the function `S` on finite sequences. -/
def ClosedUnder (S s : M) : Prop := ∀ t ∈ finSeq s, S ‘ t ∈ s

/-- `P` holds for almost all countable closed sets of reals. -/
def Alm (j F : M) (P : M → Prop) : Prop := ∃ S ∈ ((ω : M) ^ (ω : M)) ^ finSeq ((ω : M) ^ (ω : M)),
  ∀ s, IsCSet j F s → ClosedUnder S s → P s

instance closedUnder_kdefinable {K : Set M} : KDef₂ K (ClosedUnder : M → M → Prop) := by
  unfold ClosedUnder; kdefinability

instance closedUnder_definable : ℒₛₑₜ-relation[M] ClosedUnder := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma isCSet_iff {j F s : M} : IsCSet j F s ↔ s ⊆ (ω : M) ^ (ω : M) ∧ (∃ e : M, Enumerates e s) ∧
    (∀ x ∈ s, ∀ e ∈ (ω : M), rev F e x ∈ s) ∧ ∀ x ∈ s, ∀ y ∈ s, rpair j x y ∈ s :=
  ⟨fun h => ⟨h.sub, h.enum, h.rev, h.pair⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

instance isCSet_kdefinable {K : Set M} : KDef₃ K (IsCSet : M → M → M → Prop) := by
  have : KDef₃ K (fun j F s : M => s ⊆ (ω : M) ^ (ω : M) ∧ (∃ e : M, Enumerates e s) ∧
    (∀ x ∈ s, ∀ e ∈ (ω : M), rev F e x ∈ s) ∧ ∀ x ∈ s, ∀ y ∈ s, rpair j x y ∈ s) := by
    unfold Enumerates; kdefinability
  exact this.of_iff fun v => isCSet_iff

instance isCSet_definable : ℒₛₑₜ-relation₃[M] IsCSet := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma Alm.mono {j F : M} {P Q : M → Prop} (h : Alm j F P) (hPQ : ∀ s, IsCSet j F s → P s → Q s)
    : Alm j F Q := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS, fun s hs hc => hPQ s hs (h s hs hc)⟩

/-- A pair as a finite sequence. -/
lemma exists_pair_seq {s x y : M} (hx : x ∈ s) (hy : y ∈ s) : ∃ t ∈ finSeq s, t ‘ 0 = x ∧
    t ‘ 1 = y := by
  have h₀ : (∅ : M) ∈ s ^ (0 : M) := by
    obtain ⟨n, hn, h⟩ := mem_finSeq_iff.1 (empty_mem_finSeq s)
    have := domain_eq_of_mem_function h
    rw [domain_empty] at this
    rwa [← this] at h
  have h₁ := append_mem_function h₀ hx
  have h₂ := append_mem_function h₁ hy
  have h1 : (1 : M) = succ 0 := one_eq_succ_zero
  refine ⟨_, mem_finSeq_iff.2 ⟨_, ω_succ_closed (ω_succ_closed zero_mem_ω), h₂⟩, ?_, ?_⟩
  · have := congrArg (· ‘ (0 : M)) (append_restrict h₁ hy)
    rw [value_restrict' h₂ (fun z hz => mem_succ_iff.2 (.inr hz)) (by simp),
        append_value h₀ hx] at this
    exact this
  · rw [h1]; exact append_value h₁ hy

/-- A run according to a strategy of player I in which player II enumerates a closed set. -/
lemma exists_run_I (hM : M ⊨ ZF) {S X s : M} (hS : S ∈ X ^ finSeq X) (hs : s ⊆ X)
    (he : ∃ e, Enumerates e s)
    (hcl : ClosedUnder S s) : ∃ p ∈ s ^ (ω : M), FollowsI S p ∧ range p = s := by
  obtain ⟨d₀, d₁, h, hp⟩ := exists_parity hM
  obtain ⟨e, he⟩ := he
  obtain ⟨p, hps, h₁, h₂⟩ := exists_closed_run (T := evens) hcl he.1 hp.mh
  have hpX := mem_function_of_mem_function_of_subset hps hs
  refine ⟨p, hps, fun w n hw hn hev => ?_, subset_antisymm (range_subset_of_mem_function hps)
      fun v hv => ?_⟩
  · obtain rfl := isOmega_iff.1 hw
    refine followsAt_iff.2 ⟨p ‘ n, ?_, kpair_value_mem hps hn⟩
    rw [h₁ n hn (mem_evens_iff.2 hev)]
    exact kpair_value_mem hS (restrict_mem_finSeq hpX hn)
  · obtain ⟨k, hk, rfl⟩ := he.2 v hv
    have := h₂ _ (value_mem hp.m₁ hk) fun h' => hp.odd k hk (mem_evens_iff.1 h')
    rw [hp.h₁ k hk] at this
    exact mem_range_iff.2 ⟨_, this ▸ kpair_value_mem hps (value_mem hp.m₁ hk)⟩

/-- A run according to a strategy of player II in which player I enumerates a closed set, starting
with a given element. -/
lemma exists_run_II (hM : M ⊨ ZF) {S X s r : M} (hS : S ∈ X ^ finSeq X) (hs : s ⊆ X)
    (he : ∃ e, Enumerates e s)
    (hr : r ∈ s) (hcl : ClosedUnder S s) : ∃ p ∈ s ^ (ω : M), FollowsII S p ∧ range p = s ∧
        p ‘ 0 = r := by
  obtain ⟨d₀, d₁, h, hp⟩ := exists_parity hM
  obtain ⟨e, he⟩ := he
  -- an enumeration that starts with `r`
  obtain ⟨e', he'⟩ := separation_exists ((ω : M) ×ˢ s) (fun z => (kpair.π₁ z = 0 ∧ kpair.π₂ z = r) ∨
    ∃ k, kpair.π₁ z = succ k ∧ kpair.π₂ z = e ‘ k) (by definability)
  have hv : ∀ n v, ⟨n, v⟩ₖ ∈ e' ↔ (n ∈ (ω : M) ∧ v ∈ s) ∧
      ((n = 0 ∧ v = r) ∨ ∃ k, n = succ k ∧ v = e ‘ k) :=
    fun n v => by rw [he']; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hef : e' ∈ s ^ (ω : M) := by
    refine mem_function.intro (fun z hz => ((he' z).1 hz).1) fun n hn => ?_
    rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
    · refine ⟨r, (hv _ _).2 ⟨⟨hn, hr⟩, .inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
      rcases ((hv _ _).1 hy).2 with ⟨-, h'⟩ | ⟨k, h', -⟩
      · exact h'
      · exact absurd h'.symm (succ_ne_zero k)
    · refine ⟨e ‘ k, (hv _ _).2 ⟨⟨hn, value_mem he.1 hk⟩, .inr ⟨k, rfl, rfl⟩⟩, fun y hy => ?_⟩
      rcases ((hv _ _).1 hy).2 with ⟨h', -⟩ | ⟨l, h₁, h₂⟩
      · exact absurd h' (succ_ne_zero k)
      · rw [h₂, succ_inj.1 h₁]
  have he0 : e' ‘ 0 = r := value_eq hef ((hv _ _).2 ⟨⟨zero_mem_ω, hr⟩, .inl ⟨rfl, rfl⟩⟩)
  have heS : ∀ v ∈ s, ∃ n ∈ (ω : M), e' ‘ n = v := fun v hvs => by
    obtain ⟨k, hk, rfl⟩ := he.2 v hvs
    exact ⟨succ k, ω_succ_closed hk, value_eq hef ((hv _ _).2 ⟨⟨ω_succ_closed hk, hvs⟩,
        .inr ⟨k, rfl, rfl⟩⟩)⟩
  obtain ⟨p, hps, h₁, h₂⟩ := exists_closed_run (T := odds) hcl hef hp.mh
  have hpX := mem_function_of_mem_function_of_subset hps hs
  have h0 : h ‘ 0 = 0 := by
    have : d₀ ‘ 0 = 0 := by
      ext k
      exact iff_of_false (fun hk => not_mem_empty (hp.b₀ 0 zero_mem_ω k hk)) not_mem_empty
    have h' := hp.h₀ 0 zero_mem_ω
    rwa [this] at h'
  have hodd : ∀ n, IsEvenNat n → n ∉ (odds : M) := fun n hn h' => (mem_odds_iff.1 h').2 hn
  refine ⟨p, hps, fun w n hw hn hev => ?_, subset_antisymm (range_subset_of_mem_function hps)
      fun v hv => ?_, ?_⟩
  · obtain rfl := isOmega_iff.1 hw
    refine followsAt_iff.2 ⟨p ‘ n, ?_, kpair_value_mem hps hn⟩
    rw [h₁ n hn (mem_odds_iff.2 ⟨hn, hev⟩)]
    exact kpair_value_mem hS (restrict_mem_finSeq hpX hn)
  · obtain ⟨k, hk, rfl⟩ := heS v hv
    have := h₂ _ (value_mem hp.m₀ hk) (hodd _ (hp.even k hk))
    rw [hp.h₀ k hk] at this
    exact mem_range_iff.2 ⟨_, this ▸ kpair_value_mem hps (value_mem hp.m₀ hk)⟩
  · rw [h₂ 0 zero_mem_ω (hodd _ (isEvenNat_zero' hM)), h0, he0]

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

/-- Every real belongs to a countable closed set that is closed under two given functions. -/
theorem exists_cset {S₁ S₂ x : M} (hS₁ : S₁ ∈ ((ω : M) ^ (ω : M)) ^ finSeq ((ω : M) ^ (ω : M)))
    (hS₂ : S₂ ∈ ((ω : M) ^ (ω : M)) ^ finSeq ((ω : M) ^ (ω : M))) (hx : x ∈ (ω : M) ^ (ω : M)) :
    ∃ s, IsCSet j F s ∧ x ∈ s ∧ ClosedUnder S₁ s ∧ ClosedUnder S₂ s := by
  let P : M → M → M → Prop := fun p t y => (kpair.π₁ p = num 0 ∧ y = S₁ ‘ t)
      ∨ (kpair.π₁ p = num 1 ∧ y = S₂ ‘ t) ∨
    (kpair.π₁ p = num 2 ∧ y = rpair j (t ‘ 0) (t ‘ 1))
        ∨ (kpair.π₁ p = num 3 ∧ y = rev F (kpair.π₂ p) (t ‘ 0))
  have hd : ℒₛₑₜ-function₂ (fun p t : M => the (P p t)) := by
    have h₁ : KElem (Set.univ : Set M) S₁ := .of_mem trivial
    have h₂ : KElem (Set.univ : Set M) S₂ := .of_mem trivial
    have h₃ : KElem (Set.univ : Set M) j := .of_mem trivial
    have h₄ : KElem (Set.univ : Set M) F := .of_mem trivial
    have h₅ : ∀ n, KElem (Set.univ : Set M) (num n) := num_kelem
    have : KFun (Set.univ : Set M) (fun v : Fin 2 → M => the (P (v 0) (v 1))) := by
      refine KFun.the (P := fun v y => P (v 0) (v 1) y) ?_
      have h0 := h₅ 0; have h1 := h₅ 1; have h2 := h₅ 2; have h3 := h₅ 3
      have hz : KElem (Set.univ : Set M) (0 : M) := .of_mem trivial
      have ho : KElem (Set.univ : Set M) (1 : M) := .of_mem trivial
      simp only [P]
      generalize (num 0 : M) = n₀ at h0 ⊢; generalize (num 1 : M) = n₁ at h1 ⊢
      generalize (num 2 : M) = n₂ at h2 ⊢; generalize (num 3 : M) = n₃ at h3 ⊢
      refine .or ?_ (.or ?_ (.or ?_ ?_))
      · clear * - h0 h₁; kdefinability
      · clear * - h1 h₂; kdefinability
      · clear * - h2 h₃ hz ho; kdefinability
      · clear * - h3 h₄ hz; kdefinability
    exact KDef.definable this
  have hnum : ∀ i k : ℕ, i ≠ k → (num i : M) ≠ num k := fun i k hne h => hne (num_inj h)
  obtain ⟨s, hs, hxs, he, hcl⟩ := exists_closure hx (I := (ω : M) ×ˢ (ω : M))
    (exists_isEnum_prod ⟨_, isEnum_omega⟩ ⟨_, isEnum_omega⟩) _ hd
  have n01 := hnum 0 1 (by decide)
  have n02 := hnum 0 2 (by decide)
  have n03 := hnum 0 3 (by decide)
  have n10 := hnum 1 0 (by decide)
  have n12 := hnum 1 2 (by decide)
  have n13 := hnum 1 3 (by decide)
  have n20 := hnum 2 0 (by decide)
  have n21 := hnum 2 1 (by decide)
  have n23 := hnum 2 3 (by decide)
  have n30 := hnum 3 0 (by decide)
  have n31 := hnum 3 1 (by decide)
  have n32 := hnum 3 2 (by decide)
  have hin : ∀ n : ℕ, ∀ e ∈ (ω : M), (⟨num n, e⟩ₖ : M) ∈ (ω : M) ×ˢ (ω : M) := fun n e he =>
    kpair_mem_iff.2 ⟨num_mem_ω n, he⟩
  have hsub : finSeq s ⊆ finSeq ((ω : M) ^ (ω : M)) := fun t ht => by
    obtain ⟨n, hn, ht⟩ := mem_finSeq_iff.1 ht
    exact mem_finSeq_iff.2 ⟨n, hn, mem_function_of_mem_function_of_subset ht hs⟩
  refine ⟨s, ⟨hs, he, fun y hy e hee => ?_, fun y hy z hz => ?_⟩, hxs, fun t ht => ?_, fun t ht =>
      ?_⟩
  · obtain ⟨t, ht, h₁, -⟩ := exists_pair_seq hy hy
    have hv : the (P ⟨num 3, e⟩ₖ t) = rev F e y := by
      refine the_eq (.inr (.inr (.inr ⟨by simp, by simp [h₁]⟩)))
        fun w hw => by simpa [P, h₁, n30, n31, n32] using hw
    have := hcl _ (hin 3 e hee) t ht
    rw [hv] at this
    exact this (h.rev_mem hee (hs y hy))
  · obtain ⟨t, ht, h₁, h₂⟩ := exists_pair_seq hy hz
    have hv : the (P ⟨num 2, 0⟩ₖ t) = rpair j y z := by
      refine the_eq (.inr (.inr (.inl ⟨by simp, by simp [h₁, h₂]⟩)))
        fun w hw => by simpa [P, h₁, h₂, n20, n21, n23] using hw
    have := hcl _ (hin 2 0 zero_mem_ω) t ht
    rw [hv] at this
    exact this (rpair_mem h.coding (hs y hy) (hs z hz))
  · have hv : the (P ⟨num 0, 0⟩ₖ t) = S₁ ‘ t := the_eq (.inl ⟨by simp, rfl⟩)
      fun w hw => by simpa [P, n01, n02, n03] using hw
    have := hcl _ (hin 0 0 zero_mem_ω) t ht
    rw [hv] at this
    exact this (value_mem hS₁ (hsub t ht))
  · have hv : the (P ⟨num 1, 0⟩ₖ t) = S₂ ‘ t := the_eq (.inr (.inl ⟨by simp, rfl⟩))
      fun w hw => by simpa [P, n10, n12, n13] using hw
    have := hcl _ (hin 1 0 zero_mem_ω) t ht
    rw [hv] at this
    exact this (value_mem hS₂ (hsub t ht))

lemma alm_false : ¬ Alm j F fun _ => False := fun ⟨S, hS, h'⟩ => by
  obtain ⟨s, hs, -, hc, -⟩ := h.exists_cset hS hS (value_mem h.coding.1 zero_mem_ω)
  exact h' s hs hc

end IsDegSys

/-- **Almost all is an ultrafilter**, by a game with real moves. -/
theorem ADReal.alm_or (hM : M ⊨ ZF) (hR : ADReal M) {j F : M} (P : M → Prop)
    (hP : ℒₛₑₜ-predicate P) :
    Alm j F P ∨ Alm j F fun s => ¬ P s := by
  obtain ⟨A, hA⟩ := separation_exists (((ω : M) ^ (ω : M)) ^ (ω : M)) (fun p => P (range p))
    (by clear * - hP; definability)
  rcases hR _ (isReals_iff.2 rfl) A (fun p hp => isPlay_iff.2 ((hA p).1 hp).1) with ⟨S, hS, hwin⟩
      | ⟨S, hS, hwin⟩
  · refine .inl ⟨S, isStrategy_iff.1 hS, fun s hs hc => ?_⟩
    obtain ⟨p, hp, hf, hr⟩ := exists_run_I hM (isStrategy_iff.1 hS) hs.sub hs.enum hc
    exact hr ▸ ((hA p).1 (hwin p (isPlay_iff.2 (mem_function_of_mem_function_of_subset hp hs.sub))
        hf)).2
  · refine .inr ⟨S, isStrategy_iff.1 hS, fun s hs hc hPs => ?_⟩
    obtain ⟨e, he⟩ := hs.enum
    obtain ⟨p, hp, hf, hr, -⟩ := exists_run_II hM (isStrategy_iff.1 hS) hs.sub hs.enum
      (value_mem he.1 zero_mem_ω) hc
    have hp' := mem_function_of_mem_function_of_subset hp hs.sub
    exact hwin p (isPlay_iff.2 hp') hf ((hA p).2 ⟨hp', hr.symm ▸ hPs⟩)

/-- **Normality**, by a game with real moves: player I first plays a real `r`; player II wants the
set `s` of all moves to satisfy `P(s, r)`. -/
theorem ADReal.alm_normal (hM : M ⊨ ZF) (hR : ADReal M) {j c F : M} (h : IsDegSys j c F)
    (P : M → M → Prop)
    (hP : ℒₛₑₜ-relation P) (hall : ∀ r ∈ (ω : M) ^ (ω : M), Alm j F fun s => P s r) :
    Alm j F fun s => ∀ r ∈ s, P s r := by
  obtain ⟨A, hA⟩ := separation_exists (((ω : M) ^ (ω : M)) ^ (ω : M))
      (fun p => ¬ P (range p) (p ‘ 0))
    (by clear * - hP; definability)
  rcases hR _ (isReals_iff.2 rfl) A (fun p hp => isPlay_iff.2 ((hA p).1 hp).1) with ⟨S, hS, hwin⟩
      | ⟨S, hS, hwin⟩
  · exfalso
    have hS := isStrategy_iff.1 hS
    have hr : S ‘ ∅ ∈ (ω : M) ^ (ω : M) := value_mem hS (empty_mem_finSeq _)
    obtain ⟨S', hS', h'⟩ := hall _ hr
    obtain ⟨s, hs, -, hc, hc'⟩ := h.exists_cset hS hS' hr
    obtain ⟨p, hp, hf, hrp⟩ := exists_run_I hM hS hs.sub hs.enum hc
    have hp' := mem_function_of_mem_function_of_subset hp hs.sub
    have h0 : p ‘ 0 = S ‘ ∅ := by
      obtain ⟨y, h₁, h₂⟩ := followsAt_iff.1 (hf ω 0 (isOmega_iff.2 rfl) (mem_iff_mem.2 zero_mem_ω)
          (isEvenNat_zero' hM))
      have hr0 : p ↾ (0 : M) = ∅ := by
        ext z; exact iff_of_false (fun hz => by
          obtain ⟨-, i, hi, -⟩ := mem_restrict_iff.1 hz; exact not_mem_empty hi) not_mem_empty
      rw [hr0] at h₁
      rw [value_eq hp h₂, value_eq hS h₁]
    have := ((hA p).1 (hwin p (isPlay_iff.2 hp') hf)).2
    rw [h0, hrp] at this
    exact this (h' s hs hc')
  · refine ⟨S, isStrategy_iff.1 hS, fun s hs hc r hr => ?_⟩
    obtain ⟨p, hp, hf, hrp, h0⟩ := exists_run_II hM (isStrategy_iff.1 hS) hs.sub hs.enum hr hc
    have hp' := mem_function_of_mem_function_of_subset hp hs.sub
    by_contra hcon
    exact hwin p (isPlay_iff.2 hp') hf ((hA p).2 ⟨hp', by rwa [hrp, h0]⟩)

lemma Alm.definable {j F : M} {P : M → M → Prop} (hP : ℒₛₑₜ-relation P) :
    ℒₛₑₜ-predicate (fun x => Alm j F fun s => P s x) := by unfold Alm; definability

lemma Alm.kdefinable {K : Set M} {j F : M} (hj : KElem K j) (hF : KElem K F) {P : M → M → Prop}
    (hP : KDef₂ K P) :
    KDef₁ K (fun x => Alm j F fun s => P s x) := by unfold Alm; kdefinability

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

lemma cset_nth {s x n : M} (hs : IsCSet j F s) (hx : x ∈ s) (hn : n ∈ (ω : M))
    : ADPlus.nth j x n ∈ s := by
  obtain ⟨k, hk, hid⟩ := h.id
  obtain ⟨l, hl, h'⟩ := h.nth k hk n hn
  have := hs.rev x hx l hl
  rwa [h' x (hs.sub x hx), hid x (hs.sub x hx)] at this

/-- Two properties of almost all sets hold together almost always. -/
lemma alm_and {P Q : M → Prop} (hP : Alm j F P) (hQ : Alm j F Q) : Alm j F fun s => P s ∧ Q s := by
  obtain ⟨S₁, hS₁, h₁⟩ := hP
  obtain ⟨S₂, hS₂, h₂⟩ := hQ
  -- one function that codes the values of both
  obtain ⟨S, hS, hSv⟩ := exists_graph (X := finSeq ((ω : M) ^ (ω : M))) (Y := (ω : M) ^ (ω : M))
    (fun t => rpair j (S₁ ‘ t) (S₂ ‘ t)) (by definability) fun t ht =>
      rpair_mem h.coding (value_mem hS₁ ht) (value_mem hS₂ ht)
  have h01 : (1 : M) ∈ (ω : M) := one_eq_succ_zero (M := M) ▸ ω_succ_closed zero_mem_ω
  refine ⟨S, hS, fun s hs hc => ⟨h₁ s hs fun t ht => ?_, h₂ s hs fun t ht => ?_⟩⟩
  all_goals
    have ht' : t ∈ finSeq ((ω : M) ^ (ω : M)) := by
      obtain ⟨n, hn, ht⟩ := mem_finSeq_iff.1 ht
      exact mem_finSeq_iff.2 ⟨n, hn, mem_function_of_mem_function_of_subset ht hs.sub⟩
    have hv : S ‘ t = rpair j (S₁ ‘ t) (S₂ ‘ t) := value_eq hS ((hSv _ _).2 ⟨ht', rfl⟩)
  · have := h.cset_nth hs (hc t ht) zero_mem_ω
    rwa [hv, nth_rpair₀ h.coding (value_mem hS₁ ht') (value_mem hS₂ ht')] at this
  · have := h.cset_nth hs (hc t ht) h01
    rwa [hv, nth_rpair₁ h.coding (value_mem hS₁ ht') (value_mem hS₂ ht')] at this

omit h in
/-- Every real belongs to almost all sets. -/
lemma alm_mem {x : M} (hx : x ∈ (ω : M) ^ (ω : M)) : Alm j F fun s => x ∈ s := by
  obtain ⟨S, hS, hSv⟩ := exists_graph (X := finSeq ((ω : M) ^ (ω : M))) (Y := (ω : M) ^ (ω : M))
    (fun _ => x) (by definability) fun _ _ => hx
  refine ⟨S, hS, fun s _ hc => ?_⟩
  have := hc ∅ (empty_mem_finSeq s)
  rwa [value_eq hS ((hSv _ _).2 ⟨empty_mem_finSeq _, rfl⟩)] at this

lemma alm_not {P : M → Prop} (hP : Alm j F P) : ¬ Alm j F fun s => ¬ P s := fun hQ =>
  h.alm_false ((h.alm_and hP hQ).mono fun _ _ h' => h'.2 h'.1)

/-- **Constant values.** If almost all `s` have an element `r` with `P(s, r)`, one `r` works for
almost all `s`. -/
theorem alm_const (hM : M ⊨ ZF) (hR : ADReal M) (P : M → M → Prop) (hP : ℒₛₑₜ-relation P)
    (hex : Alm j F fun s => ∃ r ∈ s, P s r) : ∃ r ∈ (ω : M) ^ (ω : M), Alm j F fun s => P s r := by
  by_contra! hcon
  have hall : ∀ r ∈ (ω : M) ^ (ω : M), Alm j F fun s => ¬ P s r := fun r hr =>
    (hR.alm_or hM (fun s => P s r) (by clear * - hP; definability)).resolve_left (hcon r hr)
  have := hR.alm_normal hM h (fun s r => ¬ P s r) (by clear * - hP; definability) hall
  exact h.alm_false ((h.alm_and hex this).mono fun _ _ ⟨⟨r, hr, h₁⟩, h₂⟩ => h₂ r hr h₁)

/-- **Countable completeness.** -/
theorem alm_nat (hM : M ⊨ ZF) (hR : ADReal M) (P : M → M → Prop) (hP : ℒₛₑₜ-relation P)
    (hall : ∀ n ∈ (ω : M), Alm j F fun s => P s n) : Alm j F fun s => ∀ n ∈ (ω : M), P s n := by
  have hc : ∀ n ∈ (ω : M), (ω : M) ×ˢ ({n} : M) ∈ (ω : M) ^ (ω : M) := fun n hn => by
    refine mem_function.intro (fun z hz => ?_) fun k hk =>
        ⟨n, by simp [hk], fun y hy => by simpa [hk] using hy⟩
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_prod_iff.1 hz
    rw [mem_singleton_iff] at hy
    exact kpair_mem_iff.2 ⟨hk, hy ▸ hn⟩
  -- almost all sets contain all constant sequences
  have h₁ : Alm j F fun s => ∀ n ∈ (ω : M), (ω : M) ×ˢ ({n} : M) ∈ s := by
    obtain ⟨S, hS, hSv⟩ := exists_graph (X := finSeq ((ω : M) ^ (ω : M))) (Y := (ω : M) ^ (ω : M))
      (fun t => (ω : M) ×ˢ ({domain t} : M)) (by definability) fun t ht => by
        obtain ⟨n, hn, ht⟩ := mem_finSeq_iff.1 ht
        rw [domain_eq_of_mem_function ht]; exact hc n hn
    refine ⟨S, hS, fun s hs hcl n hn => ?_⟩
    obtain ⟨e, he⟩ := hs.enum
    have ht := restrict_mem_finSeq he.1 hn
    have ht' : e ↾ n ∈ finSeq ((ω : M) ^ (ω : M)) :=
      restrict_mem_finSeq (mem_function_of_mem_function_of_subset he.1 hs.sub) hn
    have := hcl _ ht
    rwa [value_eq hS ((hSv _ _).2 ⟨ht', rfl⟩), domain_restrict_of_play he.1 hn] at this
  have h₂ := hR.alm_normal hM h (fun s r => P s (r ‘ 0)) (by clear * - hP; definability)
    fun r hr => hall _ (value_mem hr zero_mem_ω)
  refine (h.alm_and h₁ h₂).mono fun s _ ⟨h₁, h₂⟩ n hn => ?_
  have hv : ((ω : M) ×ˢ ({n} : M)) ‘ 0 = n := value_eq (hc n hn) (by simp [zero_mem_ω])
  have := h₂ _ (h₁ n hn)
  rwa [hv] at this

/-- **The limit of a family of subsets.** If `C_s ⊆ s` is given for almost all `s`, let `Ĉ` be the
set of all reals that belong to `C_s` for almost all `s`. Then `Ĉ ∩ s = C_s` for almost all `s`. -/
theorem alm_limit (hM : M ⊨ ZF) (hR : ADReal M) (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q) :
    Alm j F fun s => ∀ v ∈ s, (Alm j F fun s' => Q s' v) ↔ Q s v := by
  have hd := Alm.definable (j := j) (F := F) hQ
  refine hR.alm_normal hM h (fun s v => (Alm j F fun s' => Q s' v) ↔ Q s v)
      (by clear * - hd hQ; definability) fun v _ => ?_
  rcases hR.alm_or hM (j := j) (F := F) (fun s => Q s v) (by clear * - hQ; definability)
      with h' | h'
  · exact h'.mono fun s _ hs => iff_of_true h' hs
  · exact h'.mono fun s _ hs => iff_of_false (fun h'' => h.alm_not h'' h') hs

end IsDegSys

end ADPlus
