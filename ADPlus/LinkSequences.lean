import ADPlus.AlgebraCalculus

/-!
# Generic sequences of links

Let `Rel` be a relation on the reals with `y Rel x ⇔ ∃ z ∀ n ⟨⟨y, x⟩, z⟩ ∈ H_n`. A *link* is a real
`a` that codes `y = bt j a`, `x = tp j a` and a witness `z = wt j a`. A real `w` codes a sequence of
links `nth j w k`. It is a chain of length `m` (`Val`) if the links number `1, …, m` belong to all
`H_n` and the upper point of each of them is the lower point of the link before it.

`IsDegSys.no_generic_links`: let `s` be a countable closed set and `G(0), G(1), …` subsets of `s` in
which the first `i + 1` links of the members of `G(i + 1)` are those of members of `G(i)`, such that
`G(i)` contains a chain of length `i` and the `k`th links meet all covers in `OD p`. Then the
generic links form an infinite descending sequence. So this is impossible if there is a rank
function. -/

universe u
namespace ADPlus
open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation
variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Links -/

/-- The lower point of the link `a`. -/
noncomputable def bt (j a : M) : M := nth j (nth j a 0) 0
/-- The upper point of the link `a`. -/
noncomputable def tp (j a : M) : M := nth j (nth j a 0) 1

instance bt_kdefinable {K : Set M} : KFun₂ K (bt : M → M → M) := by unfold bt; kdefinability
instance tp_kdefinable {K : Set M} : KFun₂ K (tp : M → M → M) := by unfold tp; kdefinability
instance bt_definable : ℒₛₑₜ-function₂[M] bt := KDef.definable (K := (∅ : Set M)) inferInstance
instance tp_definable : ℒₛₑₜ-function₂[M] tp := KDef.definable (K := (∅ : Set M)) inferInstance

lemma bt_mem {j a : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M)) :
    bt j a ∈ (ω : M) ^ (ω : M) := nth_mem hj (nth_mem hj ha zero_mem_ω) zero_mem_ω
lemma tp_mem {j a : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M)) :
    tp j a ∈ (ω : M) ^ (ω : M) := nth_mem hj (nth_mem hj ha zero_mem_ω) one_mem_ω

/-- The digits of the two points of a link are digits of the link. -/
lemma bt_digit {j a n : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    (bt j a) ‘ n = a ‘ ((j ‘ 0) ‘ ((j ‘ 0) ‘ n)) := by
  rw [bt, nth_digit hj (nth_mem hj ha zero_mem_ω) zero_mem_ω hn,
    nth_digit hj ha zero_mem_ω (value_mem (value_mem hj.1 zero_mem_ω) hn)]
lemma tp_digit {j a n : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    (tp j a) ‘ n = a ‘ ((j ‘ 0) ‘ ((j ‘ 1) ‘ n)) := by
  rw [tp, nth_digit hj (nth_mem hj ha zero_mem_ω) one_mem_ω hn,
    nth_digit hj ha zero_mem_ω (value_mem (value_mem hj.1 one_mem_ω) hn)]

/-- `w` codes a chain of length `m`. -/
def Val (j Hs m w : M) : Prop := ∀ k ∈ m, (∀ n ∈ (ω : M), nth j w (succ k) ∈ Hs ‘ n) ∧
  tp j (nth j w (succ k)) = bt j (nth j w k)

instance Val.kdefinable {K : Set M} : KDef₄ K (Val : M → M → M → M → Prop) := by
  unfold Val; kdefinability
instance Val.definable : ℒₛₑₜ-relation₄[M] Val := KDef.definable (K := (∅ : Set M)) inferInstance

/-! ### Generic sequences of links -/

/-- `G(i)` consists of codes of sequences of links and contains a chain of length `i`; the first
`i + 1` links of the members of `G(i + 1)` are those of members of `G(i)`; for each `k` the `k`th
links meet all covers of `s` in `OD p`. -/
structure IsLinkSeq (j p s Hs G : M) : Prop where
  sub : ∀ i ∈ (ω : M), G ‘ i ⊆ s
  chain : ∀ i ∈ (ω : M), ∃ w ∈ G ‘ i, Val j Hs i w
  ext : ∀ i ∈ (ω : M), ∀ w' ∈ G ‘ (succ i), ∃ w ∈ G ‘ i, ∀ k ∈ succ i, nth j w' k = nth j w k
  meets : ∀ k ∈ (ω : M), ∀ D, IsCover p s D → ∃ i ∈ (ω : M), k ∈ i ∧ ∃ C ∈ D, ∀ u ∈ G ‘ i,
    nth j u k ∈ C

/-- `b` is the limit of the `k`th links. -/
def IsLim (j G k b : M) : Prop := b ∈ (ω : M) ^ (ω : M) ∧ ∀ n ∈ (ω : M), ∃ i₀ ∈ (ω : M),
  ∀ i ∈ (ω : M), i₀ ⊆ i → ∀ u ∈ G ‘ i, (nth j u k) ‘ n = b ‘ n

lemma isLim_definable (j G : M) : ℒₛₑₜ-relation (IsLim j G) := by unfold IsLim; definability

namespace IsLinkSeq
variable {c F j p s Hs G : M} (h : IsDegSys j c F) (hs : IsCSet j F s) (hG : IsLinkSeq j p s Hs G)
include h hs hG

/-- The `k`th links form a generic sequence. -/
lemma exists_level {k : M} (hk : k ∈ (ω : M)) : ∃ L, IsGenericSeq p s L ∧ ∀ i ∈ (ω : M), k ∈ i →
    ∀ a, a ∈ L ‘ i ↔ ∃ u ∈ G ‘ i, a = nth j u k := by
  have hko := IsOrdinal.nat hk
  obtain ⟨T, hT⟩ := separation_exists ((ω : M) ×ˢ s) (fun z => kpair.π₁ z ∈ succ k ∨
    ∃ u ∈ G ‘ (kpair.π₁ z), kpair.π₂ z = nth j u k) (by clear * -; definability)
  -- the section of `T` at `i`
  obtain ⟨L, hL⟩ := exists_graph' (ω : M) (fun i => {a ∈ s ; ⟨i, a⟩ₖ ∈ T}) (by
    have : ℒₛₑₜ-relation (fun y i : M => ∀ a, a ∈ y ↔ a ∈ s ∧ ⟨i, a⟩ₖ ∈ T) := by
      clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), mem_sep_iff]; exact Iff.rfl)
  have hL' : ∀ i ∈ (ω : M), ∀ a, a ∈ L ‘ i ↔ a ∈ s ∧ (i ∈ succ k ∨ ∃ u ∈ G ‘ i, a = nth j u k) :=
    fun i hi a => by
      rw [hL i hi, mem_sep_iff, hT, kpair_mem_iff]
      simp only [kpair.π₁_kpair, kpair.π₂_kpair, hi, true_and]; tauto
  have hns : ∀ i ∈ (ω : M), ∀ u ∈ G ‘ i, nth j u k ∈ s := fun i hi u hu =>
    h.cset_nth hs (hG.sub i hi u hu) hk
  have hge : ∀ i ∈ (ω : M), i ∉ succ k → k ∈ i := fun i hi hik => by
    have := IsOrdinal.nat hi
    rcases IsOrdinal.mem_trichotomy (α := k) (β := i) with h' | rfl | h'
    exacts [h', absurd (mem_succ_self _) hik, absurd (mem_succ_iff.2 (.inr h')) hik]
  have hlt : ∀ i, k ∈ i → i ∉ succ k := fun i hki hik => by
    rcases mem_succ_iff.1 hik with rfl | h'
    exacts [mem_irrefl _ hki, mem_asymm hki h']
  refine ⟨L, ⟨fun i hi a ha => ((hL' i hi a).1 ha).1, fun i hi => ?_, fun i hi a ha => ?_,
    fun D hDp hD hsD => ?_⟩, fun i hi hki a => ?_⟩
  · obtain ⟨w, hw, -⟩ := hG.chain i hi
    exact ne_empty_iff.2 ⟨_, (hL' i hi _).2 ⟨hns i hi w hw, .inr ⟨w, hw, rfl⟩⟩⟩
  · obtain ⟨has, h'⟩ := (hL' _ (ω_succ_closed hi) a).1 ha
    refine (hL' i hi a).2 ⟨has, ?_⟩
    by_cases hik : i ∈ succ k
    · exact .inl hik
    · have hki := hge i hi hik
      rcases h' with h' | ⟨u', hu', rfl⟩
      · exact absurd h' (hlt _ (mem_succ_iff.2 (.inr hki)))
      · obtain ⟨u, hu, hk'⟩ := hG.ext i hi u' hu'
        exact .inr ⟨u, hu, hk' k (mem_succ_iff.2 (.inr hki))⟩
  · obtain ⟨i, hi, hki, C, hC, hiC⟩ := hG.meets k hk D ⟨hDp, hD, hsD⟩
    refine ⟨i, hi, C, hC, fun a ha => ?_⟩
    obtain ⟨u, hu, rfl⟩ := ((hL' i hi a).1 ha).2.resolve_left (hlt i hki)
    exact hiC u hu
  · rw [hL' i hi]
    constructor
    · exact fun h' => h'.2.resolve_left (hlt i hki)
    · rintro ⟨u, hu, rfl⟩; exact ⟨hns i hi u hu, .inr ⟨u, hu, rfl⟩⟩

/-- **The generic links.** For each `k` the limit of the `k`th links exists; for `k > 0` it belongs
to all sets `H_n`. -/
theorem exists_isLim {q k : M} (hsp : s ∈ OD p) (hq : q ∈ OD p)
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ∈ IB q ((ω : M) ^ (ω : M))) (hk : k ∈ (ω : M)) :
    ∃ b, IsLim j G k b ∧ ∀ l, k = succ l → ∀ n ∈ (ω : M), b ∈ Hs ‘ n := by
  obtain ⟨L, hL, hLG⟩ := hG.exists_level h hs hk
  obtain ⟨b, hb, hbd⟩ := hL.exists_real hsp hs.sub
  have hsub : ∀ i₀ ∈ (ω : M), ∀ i ∈ (ω : M), i₀ ⊆ i → L ‘ i ⊆ L ‘ i₀ := fun i₀ hi₀ i hi hle => by
    have := IsOrdinal.nat hi₀; have := IsOrdinal.nat hi
    rcases IsOrdinal.subset_iff.1 hle with rfl | h'
    exacts [subset_refl _, hL.mono i hi i₀ h']
  refine ⟨b, ⟨hb, fun n hn => ?_⟩, ?_⟩
  · obtain ⟨i₀, hi₀, h₀⟩ := hbd n hn
    obtain ⟨i₁, hi₁, h₁, h₂⟩ := max_ω hi₀ (ω_succ_closed hk)
    refine ⟨i₁, hi₁, fun i hi hle u hu => h₀ _ (hsub i₀ hi₀ i hi (subset_trans h₁ hle) _ ?_)⟩
    exact (hLG i hi (hle k (h₂ k (mem_succ_self k))) _).2 ⟨u, hu, rfl⟩
  · rintro l rfl n hn
    refine (hL.truth hsp hq hb hbd hs.sub _ (hHs n hn)).2 ?_
    refine (hL.decides hsp (OD.subset_of_mem hq (IB.mem_OD (hHs n hn)))).resolve_right ?_
    rintro ⟨i₀, hi₀, h₀⟩
    -- a chain of sufficient length contradicts a negative decision
    obtain ⟨i, hi, h₁, h₂⟩ := max_ω hi₀ (ω_succ_closed hk)
    obtain ⟨w, hw, hwV⟩ := hG.chain i hi
    have hli : succ l ∈ i := h₂ _ (mem_succ_self _)
    have hio := IsOrdinal.nat hi
    refine h₀ _ (hsub i₀ hi₀ i hi h₁ _ ((hLG i hi hli _).2 ⟨w, hw, rfl⟩)) ?_
    exact (hwV l (hio.transitive _ hli _ (mem_succ_self l))).1 n hn

/-- Consecutive generic links fit together. -/
lemma lim_coherent {k b b' : M} (hk : k ∈ (ω : M)) (hb : IsLim j G k b)
    (hb' : IsLim j G (succ k) b') : tp j b' = bt j b := by
  have hj := h.coding
  refine play_ext (tp_mem hj hb'.1) (bt_mem hj hb.1) fun n hn => ?_
  have h0 : ∀ m ∈ (ω : M), (j ‘ 0) ‘ m ∈ (ω : M) := fun m hm =>
    value_mem (value_mem hj.1 zero_mem_ω) hm
  have h1 : (j ‘ 1) ‘ n ∈ (ω : M) := value_mem (value_mem hj.1 one_mem_ω) hn
  obtain ⟨i₀, hi₀, h₀⟩ := hb.2 _ (h0 _ (h0 n hn))
  obtain ⟨i₁, hi₁, h₁⟩ := hb'.2 _ (h0 _ h1)
  obtain ⟨i₂, hi₂, h₂, h₃⟩ := max_ω hi₀ hi₁
  obtain ⟨i, hi, h₄, h₅⟩ := max_ω hi₂ (ω_succ_closed hk)
  obtain ⟨w, hw, hwV⟩ := hG.chain i hi
  have hwR := hs.sub w (hG.sub i hi w hw)
  rw [tp_digit hj hb'.1 hn, bt_digit hj hb.1 hn, ← h₁ i hi (subset_trans h₃ h₄) w hw,
    ← h₀ i hi (subset_trans h₂ h₄) w hw, ← tp_digit hj (nth_mem hj hwR (ω_succ_closed hk)) hn,
    ← bt_digit hj (nth_mem hj hwR hk) hn, (hwV k (h₅ k (mem_succ_self k))).2]

/-- **There is no generic sequence of links** if the links in all `H_n` decrease the values of a
function `rk` into the ordinals. -/
theorem false_of_rank {q rk : M} (hsp : s ∈ OD p) (hq : q ∈ OD p)
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ∈ IB q ((ω : M) ^ (ω : M)))
    (hrk : ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (rk ‘ x))
    (hlink : ∀ a ∈ (ω : M) ^ (ω : M), (∀ n ∈ (ω : M), a ∈ Hs ‘ n) →
      rk ‘ (bt j a) ∈ rk ‘ (tp j a)) : False := by
  have hd := isLim_definable j G
  obtain ⟨b₀, hb₀, -⟩ := hG.exists_isLim h hs hsp hq hHs zero_mem_ω
  obtain ⟨ξ, ⟨-, ⟨k, hk, b, hb, rfl⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun ξ => ∃ k ∈ (ω : M), ∃ b, IsLim j G k b ∧ rk ‘ (bt j b) = ξ)
    (by clear * - hd; definability)
    ⟨_, hrk _ (bt_mem h.coding hb₀.1), 0, zero_mem_ω, b₀, hb₀, rfl⟩
  obtain ⟨b', hb', hbH⟩ := hG.exists_isLim h hs hsp hq hHs (ω_succ_closed hk)
  have := hlink b' hb'.1 (hbH k rfl)
  rw [hG.lim_coherent h hs hk hb hb'] at this
  exact hmin _ this ⟨_, ω_succ_closed hk, b', hb', rfl⟩

end IsLinkSeq
end ADPlus
