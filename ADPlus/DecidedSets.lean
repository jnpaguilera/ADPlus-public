import ADPlus.BaireProperty
import ADPlus.ClosedSets

/-!
# Countable intersections and decided sets

* `ComOn.inter`: comeager sets are closed under countable intersections (countable choice for
reals).
* `AD.exists_comOn`: if countably many sets cover all sequences above `p`, one of them is comeager
above an extension of `p`.
* `AD.comOn_decided`: for countably many sets `B_i`, comeagerly many `h` satisfy: for all `i`,
  `h ∈ B_i` iff `B_i` is comeager above a finite initial segment of `h`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `D` is a witness for `ComOn Y p B`. -/
def ComWit (Y D p B : M) : Prop :=
  (∀ n ∈ (ω : M), ∀ q ∈ finSeq Y, p ⊆ q → ∃ d ∈ finSeq Y, q ⊆ d ∧ ⟨n, d⟩ₖ ∈ D) ∧
  ∀ r ∈ Y ^ (ω : M), p ⊆ r →
    (∀ n ∈ (ω : M), ∃ d ∈ finSeq Y, d ⊆ r ∧ ⟨n, d⟩ₖ ∈ D) → r ∈ B

instance ComWit.kdefinable {K : Set M} : KDef₄ K (ComWit : M → M → M → M → Prop) := by
  unfold ComWit; kdefinability

instance ComWit.definable : ℒₛₑₜ-relation₄[M] ComWit := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- **Countable intersections**, by countable choice for reals. -/
theorem ComOn.inter (hDC : DCReal M) {Y : M} (hY : IsAlphabet Y) {p C : M} (B : M → M)
    (hB : ℒₛₑₜ-function₁ B)
    (h : ∀ n ∈ (ω : M), ComOn Y p (B n))
    (hC : ∀ r ∈ Y ^ (ω : M), (∀ n ∈ (ω : M), r ∈ B n) → r ∈ C) : ComOn Y p C := by
  let A : M := (ω : M) ×ˢ finSeq Y
  obtain ⟨e, he⟩ : ∃ e : M, IsEnum e A :=
    exists_isEnum_prod ⟨_, isEnum_omega⟩ hY.enum
  obtain ⟨g, hg⟩ : ∃ g : M, IsEnum g ((ω : M) ×ˢ (ω : M)) :=
    exists_isEnum_prod ⟨_, isEnum_omega⟩ ⟨_, isEnum_omega⟩
  obtain ⟨f, hf, hfs⟩ := hDC.exists_seq (fun n r => r ∈ (ω : M) ^ (ω : M) ∧
      ComWit Y (subsetOf e A r) p (B n)) (by clear * - hB; definability) (fun n hn => by
    obtain ⟨D, h₁, h₂⟩ := h n hn
    obtain ⟨r, hr, hrD⟩ := exists_subsetOf he (S := D ∩ A) fun x hx => (mem_inter_iff.1 hx).2
    refine ⟨r, hr, hrD ▸ ⟨fun m hm q hq hpq => ?_, fun r hr hpr hD => h₂ r hr hpr fun m hm => ?_⟩⟩
    · obtain ⟨d, hd, hqd, hdD⟩ := h₁ m hm q hq hpq
      exact ⟨d, hd, hqd, mem_inter_iff.2 ⟨hdD, kpair_mem_iff.2 ⟨hm, hd⟩⟩⟩
    · obtain ⟨d, hd, hdr, hdD⟩ := hD m hm
      exact ⟨d, hd, hdr, (mem_inter_iff.1 hdD).1⟩) fun _ _ h => h.1
  obtain ⟨D, hD⟩ := separation_exists A (fun x => ∀ n k, ⟨kpair.π₁ x, ⟨n, k⟩ₖ⟩ₖ ∈ g →
    n ∈ (ω : M) → k ∈ (ω : M) →
    ⟨k, kpair.π₂ x⟩ₖ ∈ subsetOf e A (f ‘ n)) (by clear * -; definability)
  refine ⟨D, fun m hm q hq hpq => ?_, fun r hr hpr hrD => hC r hr fun n hn =>
    (hfs n hn).2.2 r hr hpr fun k hk => ?_⟩
  · by_cases hex : ∃ n ∈ (ω : M), ∃ k ∈ (ω : M), ⟨m, ⟨n, k⟩ₖ⟩ₖ ∈ g
    · obtain ⟨n, hn, k, hk, hmg⟩ := hex
      obtain ⟨d, hd, hqd, hdD⟩ := (hfs n hn).2.1 k hk q hq hpq
      refine ⟨d, hd, hqd, (hD _).2 ⟨kpair_mem_iff.2 ⟨hm, hd⟩, fun n' k' h' _ _ => ?_⟩⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 (hg.1 _ _ _ (by simpa using h') hmg)
      simpa using hdD
    · exact ⟨q, hq, subset_refl _, (hD _).2 ⟨kpair_mem_iff.2 ⟨hm, hq⟩, fun n k h hn hk =>
        absurd ⟨n, hn, k, hk, by simpa using h⟩ hex⟩⟩
  · obtain ⟨m, hm, hmg⟩ := hg.2 _ (kpair_mem_iff.2 ⟨hn, hk⟩)
    obtain ⟨d, hd, hdr, hdD⟩ := hrD m hm
    exact ⟨d, hd, hdr, by simpa using ((hD _).1 hdD).2 n k (by simpa using hmg) hn hk⟩

lemma ComOn.mono_above {Y p B B' : M} (h : ComOn Y p B)
    (hB : ∀ r ∈ B, r ∈ Y ^ (ω : M) → p ⊆ r → r ∈ B') :
    ComOn Y p B' := by
  obtain ⟨D, h₁, h₂⟩ := h
  exact ⟨D, h₁, fun r hr hp hD => hB r (h₂ r hr hp hD) hr hp⟩

/-- Of two finite initial segments of a sequence one extends the other. -/
lemma sub_or_sub {Y p q r : M} (hr : r ∈ Y ^ (ω : M)) (hp : p ∈ finSeq Y) (hq : q ∈ finSeq Y)
    (hpr : p ⊆ r)
    (hqr : q ⊆ r) : p ⊆ q ∨ q ⊆ p := by
  have hp' := fs_dom hp
  have hq' := fs_dom hq
  have := IsOrdinal.nat hp'.1
  have := IsOrdinal.nat hq'.1
  have hrf := IsFunction.of_mem hr
  rcases IsOrdinal.mem_trichotomy (α := domain p) (β := domain q) with h | h | h
  · exact .inl (sub_of_dom hrf hpr hqr (IsFunction.of_mem hp'.2)
      (IsOrdinal.toIsTransitive.transitive _ h))
  · exact .inl (sub_of_dom hrf hpr hqr (IsFunction.of_mem hp'.2) (h ▸ subset_refl _))
  · exact .inr (sub_of_dom hrf hqr hpr (IsFunction.of_mem hq'.2)
      (IsOrdinal.toIsTransitive.transitive _ h))

/-- The property of Baire above a finite sequence. -/
theorem AD.comOn_or_above (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : IsAlphabet Y) (A : M) {p : M}
    (hp : p ∈ finSeq Y) :
    ComOn Y p A ∨ ∃ p' ∈ finSeq Y, p ⊆ p' ∧ ComOn Y p' ((Y ^ (ω : M)) \ A) := by
  obtain ⟨A', hA'⟩ := separation_exists (Y ^ (ω : M)) (fun h => p ⊆ h → h ∈ A)
      (by clear * -; definability)
  rcases hAD.comOn_or hM hY A' with h | ⟨p', hp', h⟩
  · refine .inl ((h.mono_left (fun z hz => absurd hz not_mem_empty)).mono_above fun r hr _ hpr =>
      ((hA' r).1 hr).2 hpr)
  · right
    have key : ∀ r ∈ (Y ^ (ω : M)) \ A', r ∈ (Y ^ (ω : M)) \ A ∧ p ⊆ r := fun r hr => by
      obtain ⟨h₁, h₂⟩ := mem_sdiff_iff.1 hr
      rw [hA'] at h₂
      push Not at h₂
      exact ⟨mem_sdiff_iff.2 ⟨h₁, (h₂ h₁).2⟩, (h₂ h₁).1⟩
    obtain ⟨r, hr, hrω, hpr⟩ := h.nonempty hY hp'
    have h' := h.mono_right fun r hr _ => (key r hr).1
    rcases sub_or_sub hrω hp hp' (key r hr).2 hpr with h₁ | h₁
    · exact ⟨p', hp', h₁, h'⟩
    · exact ⟨p, hp, subset_refl _, h'.mono_left h₁⟩

/-- **Countable partitions.** -/
theorem AD.exists_comOn (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {Y : M} (hY : IsAlphabet Y)
    (B : M → M)
    (hB : ℒₛₑₜ-function₁ B) {p : M} (hp : p ∈ finSeq Y)
    (h : ∀ r ∈ Y ^ (ω : M), p ⊆ r → ∃ m ∈ (ω : M), r ∈ B m) :
    ∃ m ∈ (ω : M), ∃ p' ∈ finSeq Y, p ⊆ p' ∧ ComOn Y p' (B m) := by
  by_contra! hcon
  have h₁ : ∀ m ∈ (ω : M), ComOn Y p ((Y ^ (ω : M)) \ B m) := fun m hm => by
    refine (hAD.comOn_or_above hM hY _ hp).resolve_right ?_
    rintro ⟨p', hp', hpp, h₂⟩
    exact hcon m hm p' hp' hpp (h₂.mono_right fun r hr hrω => by
      by_contra h₃; exact (mem_sdiff_iff.1 hr).2 (mem_sdiff_iff.2 ⟨hrω, h₃⟩))
  obtain ⟨C, hC⟩ := separation_exists (Y ^ (ω : M)) (fun r => ¬ p ⊆ r) (by clear * -; definability)
  obtain ⟨r, hr, -, hpr⟩ := (ComOn.inter hDC hY (C := C) (fun m => (Y ^ (ω : M)) \ B m)
    (by clear * - hB; definability) h₁ fun r hr h₂ => (hC r).2 ⟨hr, fun hpr => by
      obtain ⟨m, hm, hrm⟩ := h r hr hpr
      exact absurd hrm (mem_sdiff_iff.1 (h₂ m hm)).2⟩).nonempty hY hp
  exact ((hC r).1 hr).2 hpr

/-- If `B` is comeager above `p`, then comeagerly many sequences are in `B` or not above `p`. -/
lemma ComOn.imp {Y p B C : M} (hY : IsAlphabet Y) (hp : p ∈ finSeq Y) (h : ComOn Y p B)
    (hC : ∀ r ∈ Y ^ (ω : M), (p ⊆ r → r ∈ B) → r ∈ C) : ComOn Y ∅ C := by
  obtain ⟨D, h₁, h₂⟩ := h
  obtain ⟨D', hD'⟩ := separation_exists ((ω : M) ×ˢ finSeq Y) (fun x => x ∈ D ∨
    (domain p ⊆ domain (kpair.π₂ x) ∧ ¬ p ⊆ kpair.π₂ x)) (by clear * -; definability)
  refine ⟨D', fun n hn q hq _ => ?_, fun r hr _ hrD => hC r hr fun hpr => h₂ r hr hpr fun n hn =>
      ?_⟩
  · obtain ⟨q', hq', hqq, hd⟩ := exists_long hY.nonempty hq (fs_dom hp).1
    by_cases hpq : p ⊆ q'
    · obtain ⟨d, hd, hqd, hdD⟩ := h₁ n hn q' hq' hpq
      exact ⟨d, hd, subset_trans hqq hqd, (hD' _).2 ⟨kpair_mem_iff.2 ⟨hn, hd⟩, .inl hdD⟩⟩
    · exact ⟨q', hq', hqq, (hD' _).2 ⟨kpair_mem_iff.2 ⟨hn, hq'⟩,
        .inr ⟨by simpa using hd, by simpa using hpq⟩⟩⟩
  · obtain ⟨d, hd, hdr, hdD⟩ := hrD n hn
    rcases ((hD' _).1 hdD).2 with h' | ⟨h₃, h₄⟩
    · exact ⟨d, hd, hdr, h'⟩
    · simp only [kpair.π₂_kpair] at h₃ h₄
      exact absurd (sub_of_dom (IsFunction.of_mem hr) hpr hdr (IsFunction.of_mem (fs_dom hp).2) h₃)
          h₄

/-- `h` decides `B`: it belongs to `B` iff `B` is comeager above a finite initial segment of `h`. -/
def Decides (Y B h : M) : Prop := h ∈ B ↔ ∃ p ∈ finSeq Y, p ⊆ h ∧ ComOn Y p B

instance Decides.kdefinable {K : Set M} : KDef₃ K (Decides : M → M → M → Prop) :=
    by unfold Decides; kdefinability

instance Decides.definable : ℒₛₑₜ-relation₃[M] Decides := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma ComOn.of_forall {Y p C : M} (hC : ∀ r ∈ Y ^ (ω : M), r ∈ C) : ComOn Y p C :=
  ⟨(ω : M) ×ˢ finSeq Y, fun _ hn q hq _ => ⟨q, hq, subset_refl _, kpair_mem_iff.2 ⟨hn, hq⟩⟩,
    fun r hr _ _ => hC r hr⟩

/-- Intersections of two comeager sets. -/
lemma ComOn.of_both (hDC : DCReal M) {Y p B B' C : M} (hY : IsAlphabet Y) (h : ComOn Y p B)
    (h' : ComOn Y p B')
    (hC : ∀ r ∈ Y ^ (ω : M), r ∈ B → r ∈ B' → r ∈ C) : ComOn Y p C := by
  classical
  have h₁ : ∀ n ∈ (ω : M), ComOn Y p (if n = 0 then B else B') := fun n _ =>
      by split_ifs; exacts [h, h']
  exact ComOn.inter hDC hY (fun n => if n = 0 then B else B')
    (ite_definable (by definability) (by definability) (by definability)) h₁ fun r hr h₂ => by
      have h₃ := h₂ 0 zero_mem_ω
      have h₄ := h₂ (succ 0) (ω_succ_closed zero_mem_ω)
      rw [ite_eq_left rfl] at h₃
      rw [ite_eq_right (succ_ne_zero 0)] at h₄
      exact hC r hr h₃ h₄

lemma ComOn.not_compl (hDC : DCReal M) {Y p B : M} (hY : IsAlphabet Y) (hp : p ∈ finSeq Y)
    (h : ComOn Y p B) :
    ¬ ComOn Y p ((Y ^ (ω : M)) \ B) := fun h' => by
  obtain ⟨r, hr, -⟩ := (ComOn.of_both hDC hY (C := (∅ : M)) h h' fun r _ h₁ h₂ =>
    absurd h₁ (mem_sdiff_iff.1 h₂).2).nonempty hY hp
  exact not_mem_empty hr

/-- `h` respects what the finite sequence with code `n` says about `B`. -/
def Respects (Y c B n h : M) : Prop := ∀ p ∈ finSeq Y, c ‘ p = n → p ⊆ h →
  (ComOn Y p B → h ∈ B) ∧ (ComOn Y p ((Y ^ (ω : M)) \ B) → h ∉ B)

lemma respects_definable (Y c B : M) : ℒₛₑₜ-relation (Respects Y c B) :=
    by unfold Respects; definability

lemma comOn_respects (hDC : DCReal M) {Y c B n C : M} (hY : IsAlphabet Y)
    (hci : ∀ s ∈ finSeq Y, ∀ t ∈ finSeq Y, c ‘ s = c ‘ t → s = t)
    (hC : ∀ h ∈ Y ^ (ω : M), Respects Y c B n h → h ∈ C) : ComOn Y ∅ C := by
  by_cases hex : ∃ p ∈ finSeq Y, c ‘ p = n
  · obtain ⟨p, hp, rfl⟩ := hex
    by_cases h₁ : ComOn Y p B
    · refine h₁.imp hY hp fun r hr h => hC r hr fun p' hp' he hpr => ?_
      obtain rfl := hci p' hp' p hp he
      exact ⟨fun _ => h hpr, fun h₂ => absurd h₂ (h₁.not_compl hDC hY hp)⟩
    by_cases h₂ : ComOn Y p ((Y ^ (ω : M)) \ B)
    · refine h₂.imp hY hp fun r hr h => hC r hr fun p' hp' he hpr => ?_
      obtain rfl := hci p' hp' p hp he
      exact ⟨fun h => absurd h h₁, fun _ => (mem_sdiff_iff.1 (h hpr)).2⟩
    · refine .of_forall fun r hr => hC r hr fun p' hp' he _ => ?_
      obtain rfl := hci p' hp' p hp he
      exact ⟨fun h => absurd h h₁, fun h => absurd h h₂⟩
  · exact .of_forall fun r hr => hC r hr fun p' hp' he _ => absurd ⟨p', hp', he⟩ hex

/-- Comeagerly many sequences have an initial segment above which `B` or its complement is comeager.
-/
lemma AD.comOn_split (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : IsAlphabet Y) (B : M) {C : M}
    (hC : ∀ h ∈ Y ^ (ω : M), (∃ p ∈ finSeq Y, p ⊆ h ∧
        (ComOn Y p B ∨ ComOn Y p ((Y ^ (ω : M)) \ B))) → h ∈ C) :
    ComOn Y ∅ C := by
  obtain ⟨D, hD⟩ := separation_exists ((ω : M) ×ˢ finSeq Y) (fun x => ComOn Y (kpair.π₂ x) B ∨
    ComOn Y (kpair.π₂ x) ((Y ^ (ω : M)) \ B)) (by clear * -; definability)
  refine ⟨D, fun n hn q hq _ => ?_, fun r hr _ hrD => ?_⟩
  · rcases hAD.comOn_or_above hM hY B hq with h | ⟨p', hp', hqp, h⟩
    · exact ⟨q, hq, subset_refl _, (hD _).2 ⟨kpair_mem_iff.2 ⟨hn, hq⟩, .inl (by simpa using h)⟩⟩
    · exact ⟨p', hp', hqp, (hD _).2 ⟨kpair_mem_iff.2 ⟨hn, hp'⟩, .inr (by simpa using h)⟩⟩
  · obtain ⟨d, hd, hdr, hdD⟩ := hrD 0 zero_mem_ω
    exact hC r hr ⟨d, hd, hdr, by simpa using ((hD _).1 hdD).2⟩

/-- **Comeagerly many sequences decide `B`.** -/
theorem AD.comOn_decides (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {Y : M} (hY : IsAlphabet Y)
    (B : M) {C : M}
    (hC : ∀ h ∈ Y ^ (ω : M), Decides Y B h → h ∈ C) : ComOn Y ∅ C := by
  obtain ⟨c, hc, hci⟩ := hY.exists_code
  have hd := respects_definable Y c B
  obtain ⟨T, hT⟩ := separation_exists (Y ^ (ω : M)) (fun h => ∀ n ∈ (ω : M), Respects Y c B n h)
    (by clear * - hd; definability)
  have h₁ : ComOn Y ∅ T := by
    obtain ⟨Z, hZ⟩ := separation_exists ((ω : M) ×ˢ (Y ^ (ω : M)))
        (fun x => Respects Y c B (kpair.π₁ x) (kpair.π₂ x))
      (by clear * - hd; definability)
    refine ComOn.inter hDC hY (fun n => {h ∈ Y ^ (ω : M) ; ⟨n, h⟩ₖ ∈ Z}) ?_ (fun n hn => ?_)
        fun r hr h => ?_
    · have : ℒₛₑₜ-relation (fun y n : M => ∀ h, h ∈ y ↔ h ∈ Y ^ (ω : M) ∧ ⟨n, h⟩ₖ ∈ Z) :=
        by clear * -; definability
      exact this.of_iff fun v => by rw [mem_ext_iff]; simp only [mem_sep_iff]; exact Iff.rfl
    · exact comOn_respects hDC hY hci fun h hh hr =>
        mem_sep_iff.2 ⟨hh, (hZ _).2 ⟨kpair_mem_iff.2 ⟨hn, hh⟩, by
        simpa using hr⟩⟩
    · exact (hT r).2 ⟨hr, fun n hn => by simpa using ((hZ _).1 (mem_sep_iff.1 (h n hn)).2).2⟩
  obtain ⟨U, hU⟩ := separation_exists (Y ^ (ω : M)) (fun h => ∃ p ∈ finSeq Y, p ⊆ h ∧
    (ComOn Y p B ∨ ComOn Y p ((Y ^ (ω : M)) \ B))) (by clear * -; definability)
  have h₂ : ComOn Y ∅ U := hAD.comOn_split hM hY B fun h hh h' => (hU h).2 ⟨hh, h'⟩
  refine ComOn.of_both hDC hY h₁ h₂ fun h hh hT' hU' => hC h hh ?_
  have hT' := ((hT h).1 hT').2
  obtain ⟨p, hp, hph, h'⟩ := ((hU h).1 hU').2
  have key : ∀ p ∈ finSeq Y, p ⊆ h → (ComOn Y p B → h ∈ B) ∧
      (ComOn Y p ((Y ^ (ω : M)) \ B) → h ∉ B) :=
    fun p hp hph => hT' _ (value_mem hc hp) p hp rfl hph
  constructor
  · intro hB
    rcases h' with h' | h'
    · exact ⟨p, hp, hph, h'⟩
    · exact absurd hB ((key p hp hph).2 h')
  · rintro ⟨p', hp', hph', h''⟩; exact (key p' hp' hph').1 h''

end ADPlus
