import ADPlus.LinkSequences

/-!
# Sets of chains with an exact rank

Let `C` be a set of codes of sequences of links and `m ∈ ω`. The pair `(m, C)` is *exact* for the
ordinal `α` (`ExactAt`) if `α` is the largest rank of the last point of a chain of length `m` in
`C`.

`IsDegSys.exists_exactAt`: if the countable closed set `s` is closed under certain operations
(`LinkClosed`) and contains a point of rank `α`, then some pair `(m, C)` with `C ⊆ s`, `C ∈ OD p`,
is exact for `α`. Otherwise every `C ∈ OD p` that contains a chain whose last point has rank at
least `α` contains such a chain whose last point has larger rank. This chain can be extended by a
point of rank at least `α`, inside a given set of each cover, and one obtains a generic sequence of
links. -/

universe u
namespace ADPlus
open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation
variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `α` is the largest rank of the last point of a chain of length `m` in `C`. -/
def ExactAt (j Hs rk m C α : M) : Prop :=
  (∃ w ∈ C, Val j Hs m w ∧ rk ‘ (bt j (nth j w m)) = α) ∧
    ∀ w ∈ C, Val j Hs m w → α ∉ rk ‘ (bt j (nth j w m))

/-- The closure properties of `s` used below: one link of a sequence can be replaced; below a point
of rank greater than `α` there is a point of rank at least `α`; there is a point of rank at least
`α`. -/
structure LinkClosed (j Hs rk s α : M) : Prop where
  replace : ∀ w ∈ s, ∀ a ∈ s, ∀ m ∈ (ω : M), ∃ w' ∈ s, (∀ k ∈ m, nth j w' k = nth j w k) ∧
    nth j w' m = a
  step : ∀ a ∈ s, α ∈ rk ‘ (bt j a) → ∃ a' ∈ s, (∀ n ∈ (ω : M), a' ∈ Hs ‘ n) ∧
    tp j a' = bt j a ∧ α ⊆ rk ‘ (bt j a')
  start : ∃ a ∈ s, α ⊆ rk ‘ (bt j a)

/-- `C` meets the first `n` demands: if `a < n` codes `(k, l)`, the `k`th links of the members of
`C` belong to one member of the `l`th cover. -/
def MeetsDemands (j g E n C : M) : Prop := ∀ a ∈ n, ∀ k ∈ (ω : M), ∀ l ∈ (ω : M),
  ⟨a, ⟨k, l⟩ₖ⟩ₖ ∈ g → ∃ B ∈ E ‘ l, ∀ u ∈ C, nth j u k ∈ B

lemma meetsDemands_definable (j g E : M) : ℒₛₑₜ-relation (MeetsDemands j g E) := by
  unfold MeetsDemands; definability

section local_
variable {j c F p s g E Hs rk α : M} (h : IsDegSys j c F) (hs : IsCSet j F s) (hsp : s ∈ OD p)
  (hjp : j ∈ OD p)

include h hs hsp hjp in
/-- Every `w ∈ s` has a neighborhood in `OD p` that meets finitely many demands. -/
lemma exists_demands (hg : IsEnum g ((ω : M) ×ˢ (ω : M)))
    (hE : ∀ l ∈ (ω : M), IsCover p s (E ‘ l)) {w : M} (hw : w ∈ s) :
    ∀ n ∈ (ω : M), ∃ D ∈ OD p, D ⊆ s ∧ w ∈ D ∧ MeetsDemands j g E n D := by
  have hd := meetsDemands_definable j g E
  apply naturalNumber_induction
  · clear * - hd; definability
  · exact ⟨s, hsp, subset_refl _, hw, fun a ha => absurd ha not_mem_empty⟩
  · rintro n hn ⟨D, hDp, hDs, hwD, hD⟩
    by_cases hex : ∃ k ∈ (ω : M), ∃ l ∈ (ω : M), ⟨n, ⟨k, l⟩ₖ⟩ₖ ∈ g
    · obtain ⟨k, hk, l, hl, hgn⟩ := hex
      obtain ⟨-, hB, hsE⟩ := hE l hl
      obtain ⟨B, hBE, hwB⟩ := mem_sUnion_iff.1 (hsE _ (h.cset_nth hs hw hk))
      have hBp := (hB B hBE).2
      have hkp := ordinal_mem_OD p (IsOrdinal.nat hk)
      obtain ⟨D', hD'p, hD'⟩ := (OD.isDefClosed p).sep_mem (P := fun u => nth j u k ∈ B)
        (by clear * - hBp hkp hjp; kdefinability) hDp
      refine ⟨D', hD'p, fun u hu => hDs u ((hD' u).1 hu).1, (hD' w).2 ⟨hwD, hwB⟩,
        fun a ha k' hk' l' hl' hga => ?_⟩
      rcases mem_succ_iff.1 ha with rfl | ha
      · obtain ⟨rfl, rfl⟩ := kpair_iff.1 (hg.1 _ _ _ hga hgn)
        exact ⟨B, hBE, fun u hu => ((hD' u).1 hu).2⟩
      · obtain ⟨B', hB', h'⟩ := hD a ha k' hk' l' hl' hga
        exact ⟨B', hB', fun u hu => h' u ((hD' u).1 hu).1⟩
    · refine ⟨D, hDp, hDs, hwD, fun a ha k hk l hl hga => ?_⟩
      rcases mem_succ_iff.1 ha with rfl | ha
      exacts [absurd ⟨k, hk, l, hl, hga⟩ hex, hD a ha k hk l hl hga]

include h hs hsp hjp in
/-- **One step.** A chain in `C` whose last point has rank greater than `α` can be extended, and the
extension has a neighborhood that meets finitely many demands. -/
lemma exists_step (hg : IsEnum g ((ω : M) ×ˢ (ω : M))) (hE : ∀ l ∈ (ω : M), IsCover p s (E ‘ l))
    (hc : LinkClosed j Hs rk s α) {m n C w : M} (hm : m ∈ (ω : M)) (hn : n ∈ (ω : M))
    (hCp : C ∈ OD p) (hCs : C ⊆ s) (hwC : w ∈ C) (hwV : Val j Hs m w)
    (hwα : α ∈ rk ‘ (bt j (nth j w m))) : ∃ C' ∈ OD p, C' ⊆ s ∧ MeetsDemands j g E n C' ∧
      (∀ w' ∈ C', ∃ w ∈ C, ∀ k ∈ succ m, nth j w' k = nth j w k) ∧
      ∃ w' ∈ C', Val j Hs (succ m) w' ∧ α ⊆ rk ‘ (bt j (nth j w' (succ m))) := by
  have hws := hCs w hwC
  obtain ⟨a, ha, haH, hat, haα⟩ := hc.step _ (h.cset_nth hs hws hm) hwα
  obtain ⟨w', hw's, hw'k, hw'm⟩ := hc.replace w hws a ha _ (ω_succ_closed hm)
  obtain ⟨D, hDp, hDs, hwD, hD⟩ := exists_demands h hs hsp hjp hg hE hw's n hn
  have hmp := ordinal_mem_OD p (IsOrdinal.nat (ω_succ_closed hm))
  obtain ⟨C', hC'p, hC'⟩ := (OD.isDefClosed p).sep_mem
    (P := fun u => ∃ w ∈ C, ∀ k ∈ succ m, nth j u k = nth j w k)
    (by generalize succ m = m' at hmp; clear * - hCp hmp hjp; kdefinability) hDp
  refine ⟨C', hC'p, fun u hu => hDs u ((hC' u).1 hu).1, fun a ha k hk l hl hga => ?_,
    fun u hu => ((hC' u).1 hu).2, w', (hC' w').2 ⟨hwD, w, hwC, hw'k⟩, fun k hk => ?_,
    hw'm.symm ▸ haα⟩
  · obtain ⟨B, hB, h'⟩ := hD a ha k hk l hl hga
    exact ⟨B, hB, fun u hu => h' u ((hC' u).1 hu).1⟩
  · rcases mem_succ_iff.1 hk with rfl | hkm
    · rw [hw'm, hw'k k (mem_succ_self k)]; exact ⟨haH, hat⟩
    · rw [hw'k k hk, hw'k _ (succ_mem_succ (IsOrdinal.nat hm) hkm)]; exact hwV k hkm

/-- A sequence of positions `(i, C_i)` gives a generic sequence of links. -/
lemma isLinkSeq_of_positions {f : M} (hg : IsEnum g ((ω : M) ×ˢ (ω : M)))
    (hE : ∀ D, IsCover p s D → ∃ l ∈ (ω : M), ∀ C ∈ E ‘ l, C ∈ D)
    (h₀ : ∀ i ∈ (ω : M), kpair.π₁ (f ‘ i) = i ∧ kpair.π₂ (f ‘ i) ⊆ s ∧
      ∃ w ∈ kpair.π₂ (f ‘ i), Val j Hs i w)
    (h₁ : ∀ i ∈ (ω : M), (∀ w' ∈ kpair.π₂ (f ‘ (succ i)), ∃ w ∈ kpair.π₂ (f ‘ i), ∀ k ∈ succ i,
      nth j w' k = nth j w k) ∧ MeetsDemands j g E (succ i) (kpair.π₂ (f ‘ (succ i)))) :
    ∃ G, IsLinkSeq j p s Hs G := by
  obtain ⟨G, hG⟩ := exists_graph' (ω : M) (fun i => kpair.π₂ (f ‘ i)) (by clear * -; definability)
  refine ⟨G, fun i hi => hG i hi ▸ (h₀ i hi).2.1, fun i hi => hG i hi ▸ (h₀ i hi).2.2,
    fun i hi => ?_, fun k hk D hD => ?_⟩
  · rw [hG i hi, hG _ (ω_succ_closed hi)]; exact (h₁ i hi).1
  · obtain ⟨l, hl, hlD⟩ := hE D hD
    obtain ⟨a, ha, hga⟩ := hg.2 _ (kpair_mem_iff.2 ⟨hk, hl⟩)
    obtain ⟨i, hi, h₂, h₃⟩ := max_ω ha hk
    have hle : ∀ b ∈ (ω : M), b ⊆ i → b ∈ succ i := fun b hb hbi => by
      have := IsOrdinal.nat hb; have := IsOrdinal.nat hi
      exact mem_succ_iff.2 (IsOrdinal.subset_iff.1 hbi)
    obtain ⟨B, hB, h'⟩ := (h₁ i hi).2 a (hle a ha h₂) k hk l hl hga
    exact ⟨_, ω_succ_closed hi, hle k hk h₃, B, hlD B hB, by rw [hG _ (ω_succ_closed hi)]; exact h'⟩

include h hs hsp hjp in
/-- **Exact positions exist.** -/
theorem exists_exactAt (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {q : M} (hq : q ∈ OD p)
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ∈ IB q ((ω : M) ^ (ω : M)))
    (hrk : ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (rk ‘ x))
    (hlink : ∀ a ∈ (ω : M) ^ (ω : M), (∀ n ∈ (ω : M), a ∈ Hs ‘ n) →
      rk ‘ (bt j a) ∈ rk ‘ (tp j a)) (hα : IsOrdinal α) (hc : LinkClosed j Hs rk s α) :
    ∃ m ∈ (ω : M), ∃ C ∈ OD p, C ⊆ s ∧ ExactAt j Hs rk m C α := by
  by_contra! hcon
  obtain ⟨e, he⟩ := hs.enum
  obtain ⟨P₀, e₀, hP₀, he₀⟩ := h.exists_enum_conditions hM hAD hDC he hsp
  obtain ⟨E, hE, hEc⟩ := h.exists_enum_covers hM hAD hDC he hsp
  obtain ⟨g, hg⟩ : ∃ g : M, IsEnum g ((ω : M) ×ˢ (ω : M)) :=
    exists_isEnum_prod ⟨_, isEnum_omega⟩ ⟨_, isEnum_omega⟩
  -- a chain with last point of rank at least `α` gives one of greater rank
  have hup : ∀ m ∈ (ω : M), ∀ C ∈ OD p, C ⊆ s → (∃ w ∈ C, Val j Hs m w ∧
      α ⊆ rk ‘ (bt j (nth j w m))) → ∃ w ∈ C, Val j Hs m w ∧ α ∈ rk ‘ (bt j (nth j w m)) := by
    rintro m hm C hC hCs ⟨w, hw, hwV, hwα⟩
    have := hrk _ (bt_mem h.coding (nth_mem h.coding (hs.sub w (hCs w hw)) hm))
    rcases IsOrdinal.subset_iff.1 hwα with he | h'
    · by_contra! hno
      exact hcon m hm C hC hCs ⟨⟨w, hw, hwV, he.symm⟩, hno⟩
    · exact ⟨w, hw, hwV, h'⟩
  -- the countable set of positions
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ×ˢ P₀) (fun z => ∃ w ∈ kpair.π₂ z,
    Val j Hs (kpair.π₁ z) w ∧ α ⊆ rk ‘ (bt j (nth j w (kpair.π₁ z)))) (by clear * -; definability)
  have hP' : ∀ m C, ⟨m, C⟩ₖ ∈ P ↔ (m ∈ (ω : M) ∧ C ⊆ s ∧ C ∈ OD p) ∧ ∃ w ∈ C, Val j Hs m w ∧
      α ⊆ rk ‘ (bt j (nth j w m)) := fun m C => by
    rw [hP, kpair_mem_iff, hP₀, kpair.π₁_kpair, kpair.π₂_kpair]
    constructor
    · rintro ⟨⟨hm, h₁, h₂, -⟩, h₃⟩; exact ⟨⟨hm, h₁, h₂⟩, h₃⟩
    · rintro ⟨⟨hm, h₁, h₂⟩, w, hw, h₃⟩
      exact ⟨⟨hm, h₁, h₂, ne_empty_iff.2 ⟨w, hw⟩⟩, w, hw, h₃⟩
  have hPe : ∃ e : M, IsEnum e P := by
    obtain ⟨e₁, he₁⟩ := exists_isEnum_prod ⟨_, isEnum_omega (M := M)⟩ ⟨e₀, (⟨fun n a b ha hb =>
      (value_eq he₀.1 ha).symm.trans (value_eq he₀.1 hb), fun C hC => by
        obtain ⟨n, hn, rfl⟩ := he₀.2 C hC
        exact ⟨n, hn, kpair_value_mem he₀.1 hn⟩⟩ : IsEnum e₀ P₀)⟩
    exact ⟨e₁, he₁.1, fun z hz => he₁.2 z ((hP z).1 hz).1⟩
  obtain ⟨a₀, ha₀, ha₀α⟩ := hc.start
  obtain ⟨w₀, hw₀, -, hw₀a⟩ := hc.replace a₀ ha₀ a₀ ha₀ 0 zero_mem_ω
  have hstart : ⟨0, s⟩ₖ ∈ P := (hP' _ _).2 ⟨⟨zero_mem_ω, subset_refl _, hsp⟩, w₀, hw₀,
    fun k hk => absurd hk not_mem_empty, hw₀a.symm ▸ ha₀α⟩
  have hMd := meetsDemands_definable j g E
  obtain ⟨f, hf, hf0, hfs⟩ := exists_generic_sequence hPe hstart
    (fun z z' => kpair.π₁ z' = succ (kpair.π₁ z) ∧ ∀ w' ∈ kpair.π₂ z', ∃ w ∈ kpair.π₂ z,
      ∀ k ∈ succ (kpair.π₁ z), nth j w' k = nth j w k)
    (fun i z' => MeetsDemands j g E (succ i) (kpair.π₂ z')) (by clear * -; definability)
    (by clear * - hMd; definability) fun i hi z hz => by
      obtain ⟨m, hm, C, -, rfl⟩ := mem_prod_iff.1 ((hP z).1 hz).1
      obtain ⟨⟨-, hCs, hCp⟩, hw⟩ := (hP' _ _).1 hz
      obtain ⟨w, hwC, hwV, hwα⟩ := hup m hm C hCp hCs hw
      obtain ⟨C', hC'p, hC's, hC'M, hC'e, hC'w⟩ :=
        exists_step h hs hsp hjp hg hE hc hm (ω_succ_closed hi) hCp hCs hwC hwV hwα
      refine ⟨⟨succ m, C'⟩ₖ, (hP' _ _).2 ⟨⟨ω_succ_closed hm, hC's, hC'p⟩, hC'w⟩, ?_, ?_⟩
      · simpa using hC'e
      · simpa using hC'M
  -- the `i`th position has length `i`
  have hlen : ∀ i ∈ (ω : M), kpair.π₁ (f ‘ i) = i := by
    apply naturalNumber_induction
    · clear * -; definability
    · rw [hf0]; simp
    · intro i hi ih; rw [(hfs i hi).1.1, ih]
  have hfP : ∀ i ∈ (ω : M), kpair.π₂ (f ‘ i) ⊆ s ∧ ∃ w ∈ kpair.π₂ (f ‘ i), Val j Hs i w :=
    fun i hi => by
      have h₁ := value_mem hf hi
      have h₂ := hlen i hi
      obtain ⟨m, -, C, -, he⟩ := mem_prod_iff.1 ((hP _).1 h₁).1
      rw [he] at h₁ h₂ ⊢
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h₂ ⊢
      subst h₂
      obtain ⟨⟨-, hCs, -⟩, w, hw, hwV, -⟩ := (hP' _ _).1 h₁
      exact ⟨hCs, w, hw, hwV⟩
  obtain ⟨G, hG⟩ := isLinkSeq_of_positions (j := j) (Hs := Hs) (f := f) hg hEc
    (fun i hi => ⟨hlen i hi, hfP i hi⟩) fun i hi => ⟨by
      have := (hfs i hi).1.2
      rwa [hlen i hi] at this, (hfs i hi).2⟩
  exact hG.false_of_rank h hs hsp hq hHs hrk hlink

end local_
end ADPlus
