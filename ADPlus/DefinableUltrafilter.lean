import ADPlus.SaturatedSets

/-!
# Ultrafilters in `OD p`

`exists_isUF`: let `J ∈ OD p` be a proper ideal on the subsets of `ω` in `OD p` that contains all
natural numbers. There is an ultrafilter `U ∈ OD p` as in `IsUF p U` that is disjoint from `J`. The
sets are decided one after the other in the order of the enumeration `enum p`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `J` is a proper ideal on the subsets of `ω` in `OD p`, contains all natural numbers and belongs
to `OD p`. -/
structure IsIdeal (p J : M) : Prop where
  mem : J ∈ OD p
  nat : ∀ m ∈ (ω : M), m ∈ J
  down : ∀ a ∈ J, ∀ b ∈ OD p, b ⊆ a → b ∈ J
  union : ∀ a ∈ J, ∀ b ∈ J, a ∪ b ∈ J
  proper : (ω : M) ∉ J

/-- The next filter: `f` is the sequence of the filters before, and `z = ⟨p, J⟩`. -/
def UltStep (z f d : M) : Prop := (d ⊆ (ω : M) ∧ d ∈ OD (kpair.π₁ z)) ∧ ((ω : M) \ d ∈ kpair.π₂ z ∨
  ∃ η ∈ domain f, d ∈ f ‘ η ∨ ((∀ b ∈ f ‘ η, b ∩ enum (kpair.π₁ z) η ∉ kpair.π₂ z) ∧
    ∃ b ∈ f ‘ η, b ∩ enum (kpair.π₁ z) η ⊆ d))

instance UltStep.kdefinable {K : Set M} : KDef₃ K (UltStep : M → M → M → Prop) := by
  unfold UltStep; kdefinability

instance UltStep.definable : ℒₛₑₜ-relation₃[M] UltStep := KDef.definable (K := (∅ : Set M))
    inferInstance

noncomputable def ultMap (z f : M) : M := {d ∈ ℘ (ω : M) ; UltStep z f d}

lemma mem_ultMap_iff {z f d : M} : d ∈ ultMap z f ↔ UltStep z f d := by
  rw [ultMap, mem_sep_iff, mem_power_iff]; exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

instance ultMap.kdefinable {K : Set M} : KFun₂ K (ultMap : M → M → M) := by
  have : KDef₃ K (fun a z f : M => ∀ d, d ∈ a ↔ UltStep z f d) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_ultMap_iff]
  exact Iff.rfl

/-- The filter at the stage `α`. -/
noncomputable def ultStage (p J α : M) : M := trec ultMap ⟨p, J⟩ₖ α

instance ultStage.kdefinable {K : Set M} : KFun₃ K (ultStage : M → M → M → M) := by
  have := trec_kdefinable (ultMap.kdefinable (K := K))
  unfold ultStage; kdefinability

instance ultStage.definable : ℒₛₑₜ-function₃[M] ultStage := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- `d` belongs to the filter after the decision at the stage `η`. -/
def UltNext (p J η d : M) : Prop := d ∈ ultStage p J η ∨
  ((∀ b ∈ ultStage p J η, b ∩ enum p η ∉ J) ∧ ∃ b ∈ ultStage p J η, b ∩ enum p η ⊆ d)

lemma mem_ultStage_iff {p J α d : M} (hα : IsOrdinal α) : d ∈ ultStage p J α ↔
    (d ⊆ (ω : M) ∧ d ∈ OD p) ∧ ((ω : M) \ d ∈ J ∨ ∃ η ∈ α, UltNext p J η d) := by
  obtain ⟨f, -, hd, hv, h⟩ := trec_spec (F := ultMap) (p := ⟨p, J⟩ₖ)
    (KFun₂.definable₁ (ultMap.kdefinable (K := (∅ : Set M))) _) hα
  rw [ultStage, h, mem_ultMap_iff, UltStep, kpair.π₁_kpair, kpair.π₂_kpair, hd]
  refine and_congr_right fun _ => or_congr_right (exists_congr fun η =>
    and_congr_right fun hη => ?_)
  rw [hv η hη]; exact Iff.rfl

section
variable {p J : M} (hJ : IsIdeal p J)

lemma ultStage_sub {α d : M} (hα : IsOrdinal α) (h : d ∈ ultStage p J α) : d ⊆ (ω : M) ∧ d ∈ OD p :=
  ((mem_ultStage_iff hα).1 h).1

lemma ultStage_base {α d : M} (hα : IsOrdinal α) (hd : d ⊆ (ω : M)) (hdp : d ∈ OD p)
    (h : (ω : M) \ d ∈ J) : d ∈ ultStage p J α := (mem_ultStage_iff hα).2 ⟨⟨hd, hdp⟩, .inl h⟩

lemma ultStage_mono {α β d : M} (hα : IsOrdinal α) (hβ : β ∈ α) (h : d ∈ ultStage p J β) :
    d ∈ ultStage p J α :=
  (mem_ultStage_iff hα).2 ⟨ultStage_sub (.of_mem hβ) h, .inr ⟨β, hβ, .inl h⟩⟩

lemma enum_mem_OD {p η : M} (hη : IsOrdinal η) : enum p η ∈ OD p := ⟨η, hη, rfl⟩

lemma sdiff_omega_mem {p d : M} (hd : d ∈ OD p) : (ω : M) \ d ∈ OD p :=
  (OD.isDefClosed p).sdiff_mem (OD.omega p) hd

include hJ

lemma ultStage_not_mem : ∀ α, IsOrdinal α → ∀ d ∈ ultStage p J α, d ∉ J := by
  by_contra! hcon
  obtain ⟨α, hα, d, hd, hdJ⟩ := hcon
  obtain ⟨α, ⟨hα, ⟨d, hd, hdJ⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun α => ∃ d ∈ ultStage p J α, d ∈ J) (by clear * -; definability) ⟨α, hα, d, hd, hdJ⟩
  obtain ⟨⟨hdω, -⟩, h | ⟨η, hη, h | ⟨h₁, b, hb, h₂⟩⟩⟩ := (mem_ultStage_iff hα).1 hd
  · have := hJ.union _ hdJ _ h
    rw [show d ∪ ((ω : M) \ d) = ω by
      ext i; simp only [mem_union_iff, mem_sdiff_iff]
      exact ⟨fun h => h.elim (hdω i) fun h => h.1, fun hi => by tauto⟩] at this
    exact hJ.proper this
  · exact hmin η hη ⟨d, h, hdJ⟩
  · exact h₁ b hb (hJ.down _ hdJ _ ((OD.isDefClosed p).inter_mem (ultStage_sub (.of_mem hη) hb).2
      (enum_mem_OD (.of_mem hη))) h₂)

lemma ultStage_up : ∀ α, IsOrdinal α → ∀ d ∈ ultStage p J α, ∀ d' ∈ OD p, d' ⊆ (ω : M) → d ⊆ d' →
    d' ∈ ultStage p J α := by
  have hd : ℒₛₑₜ-relation (fun p x : M => x ∈ OD p) :=
    KDef.definable (K := (∅ : Set M)) OD.kdefinable
  by_contra! hcon
  obtain ⟨α, ⟨hα, ⟨d, hd, d', hd', hω, hdd, h'⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun α => ∃ d ∈ ultStage p J α, ∃ d', d' ∈ OD p ∧ d' ⊆ (ω : M) ∧ d ⊆ d' ∧ d' ∉ ultStage p J α)
    (by
      have h₁ := kelem_univ p; have h₂ := kelem_univ J
      refine KDef.definable (K := Set.univ) (k := 1) ?_
      clear * - h₁ h₂; kdefinability) hcon
  refine h' ((mem_ultStage_iff hα).2 ⟨⟨hω, hd'⟩, ?_⟩)
  obtain ⟨-, h | ⟨η, hη, h | ⟨h₁, b, hb, h₂⟩⟩⟩ := (mem_ultStage_iff hα).1 hd
  · exact .inl (hJ.down _ h _ (sdiff_omega_mem hd') fun i hi => by
      rw [mem_sdiff_iff] at hi ⊢; exact ⟨hi.1, fun h => hi.2 (hdd i h)⟩)
  · refine .inr ⟨η, hη, .inl ?_⟩
    by_contra h₁; exact hmin η hη ⟨d, h, d', hd', hω, hdd, h₁⟩
  · exact .inr ⟨η, hη, .inr ⟨h₁, b, hb, subset_trans h₂ hdd⟩⟩

lemma ultStage_inter : ∀ α, IsOrdinal α → ∀ d ∈ ultStage p J α, ∀ d' ∈ ultStage p J α,
    d ∩ d' ∈ ultStage p J α := by
  by_contra! hcon
  obtain ⟨α, ⟨hα, ⟨d, hd, d', hd', h'⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun α => ∃ d ∈ ultStage p J α, ∃ d' ∈ ultStage p J α, d ∩ d' ∉ ultStage p J α)
    (by clear * -; definability) hcon
  push Not at hmin
  obtain ⟨hdω, hdp⟩ := ultStage_sub hα hd
  obtain ⟨hdω', hdp'⟩ := ultStage_sub hα hd'
  have hi : d ∩ d' ∈ OD p := (OD.isDefClosed p).inter_mem hdp hdp'
  have hiω : d ∩ d' ⊆ (ω : M) := fun i hi => hdω i (mem_inter_iff.1 hi).1
  -- after the decision at the stage `η` the filter is still closed under intersections
  have key : ∀ η ∈ α, UltNext p J η d → UltNext p J η d' → False := fun η hη h₁ h₂ => by
    refine h' ((mem_ultStage_iff hα).2 ⟨⟨hiω, hi⟩, .inr ⟨η, hη, ?_⟩⟩)
    rcases h₁ with h₁ | ⟨hc, b, hb, h₁⟩ <;> rcases h₂ with h₂ | ⟨hc', b', hb', h₂⟩
    · exact .inl (hmin η hη d h₁ d' h₂)
    · refine .inr ⟨hc', _, hmin η hη d h₁ b' hb', fun i hi => ?_⟩
      simp only [mem_inter_iff] at hi ⊢
      exact ⟨hi.1.1, h₂ i (mem_inter_iff.2 ⟨hi.1.2, hi.2⟩)⟩
    · refine .inr ⟨hc, _, hmin η hη b hb d' h₂, fun i hi => ?_⟩
      simp only [mem_inter_iff] at hi ⊢
      exact ⟨h₁ i (mem_inter_iff.2 ⟨hi.1.1, hi.2⟩), hi.1.2⟩
    · refine .inr ⟨hc, _, hmin η hη b hb b' hb', fun i hi => ?_⟩
      simp only [mem_inter_iff] at hi ⊢
      exact ⟨h₁ i (mem_inter_iff.2 ⟨hi.1.1, hi.2⟩), h₂ i (mem_inter_iff.2 ⟨hi.1.2, hi.2⟩)⟩
  have hstep : ∀ {η ζ e}, ζ ∈ α → η ∈ ζ → UltNext p J η e → e ⊆ (ω : M) → e ∈ OD p →
      UltNext p J ζ e := fun hζ hη h hω hp =>
    .inl ((mem_ultStage_iff (.of_mem hζ)).2 ⟨⟨hω, hp⟩, .inr ⟨_, hη, h⟩⟩)
  rcases ((mem_ultStage_iff hα).1 hd).2 with h₁ | ⟨η, hη, h₁⟩ <;>
    rcases ((mem_ultStage_iff hα).1 hd').2 with h₂ | ⟨ζ, hζ, h₂⟩
  · refine h' (ultStage_base hα hiω hi ?_)
    refine hJ.down _ (hJ.union _ h₁ _ h₂) _ (sdiff_omega_mem hi) fun i hi => ?_
    simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff] at hi ⊢
    tauto
  · exact key ζ hζ (.inl (ultStage_base (.of_mem hζ) hdω hdp h₁)) h₂
  · exact key η hη h₁ (.inl (ultStage_base (.of_mem hη) hdω' hdp' h₂))
  · have := IsOrdinal.of_mem hη; have := IsOrdinal.of_mem hζ
    rcases IsOrdinal.mem_trichotomy (α := η) (β := ζ) with h | rfl | h
    · exact key ζ hζ (hstep hζ h h₁ hdω hdp) h₂
    · exact key η hη h₁ h₂
    · exact key η hη h₁ (hstep hη h h₂ hdω' hdp')

/-- **Existence of ultrafilters in `OD p`.** -/
theorem exists_isUF : ∃ U, IsUF p U ∧ ∀ a ∈ U, a ∉ J := by
  have hK := OD.isDefClosed p
  obtain ⟨U, hU, hUm⟩ := hK.sep_mem (A := ℘ (ω : M))
    (P := fun d => ∃ α, IsOrdinal α ∧ d ∈ ultStage p J α) (by
      have h₁ : KElem (OD p) p := .of_mem (self_mem_OD p)
      have h₂ : KElem (OD p) J := .of_mem hJ.mem
      clear * - h₁ h₂; kdefinability) (OD.fun₁ power inferInstance (OD.omega p))
  have hU' : ∀ d, d ∈ U ↔ ∃ α, IsOrdinal α ∧ d ∈ ultStage p J α := fun d =>
    (hUm d).trans ⟨fun h => h.2, fun ⟨α, hα, h⟩ =>
      ⟨mem_power_iff.2 (ultStage_sub hα h).1, α, hα, h⟩⟩
  have hinter : ∀ a ∈ U, ∀ b ∈ U, a ∩ b ∈ U := fun a ha b hb => by
    obtain ⟨α, hα, ha⟩ := (hU' a).1 ha
    obtain ⟨β, hβ, hb⟩ := (hU' b).1 hb
    rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with h | rfl | h
    · exact (hU' _).2 ⟨β, hβ, ultStage_inter hJ β hβ _ (ultStage_mono hβ h ha) _ hb⟩
    · exact (hU' _).2 ⟨α, hα, ultStage_inter hJ α hα _ ha _ hb⟩
    · exact (hU' _).2 ⟨α, hα, ultStage_inter hJ α hα _ ha _ (ultStage_mono hα h hb)⟩
  have hup : ∀ a ∈ U, ∀ b ∈ OD p, b ⊆ (ω : M) → a ⊆ b → b ∈ U := fun a ha b hb hbω hab => by
    obtain ⟨α, hα, ha⟩ := (hU' a).1 ha
    exact (hU' b).2 ⟨α, hα, ultStage_up hJ α hα a ha b hb hbω hab⟩
  have hnot : ∀ a ∈ U, a ∉ J := fun a ha => by
    obtain ⟨α, hα, ha⟩ := (hU' a).1 ha; exact ultStage_not_mem hJ α hα a ha
  have hbase : ∀ d ∈ OD p, d ⊆ (ω : M) → (ω : M) \ d ∈ J → d ∈ U := fun d hd hdω h =>
    (hU' d).2 ⟨∅, .empty, ultStage_base .empty hdω hd h⟩
  refine ⟨U, ⟨hU, fun a ha => mem_power_iff.1 ((hUm a).1 ha).1, fun a ha => ?_, fun a ha haω => ?_,
    hinter, hup, fun a ha m hm => ?_⟩, hnot⟩
  · obtain ⟨α, hα, ha⟩ := (hU' a).1 ha; exact (ultStage_sub hα ha).2
  · obtain ⟨η, hη, rfl⟩ := id ha
    by_cases hc : ∀ b ∈ ultStage p J η, b ∩ enum p η ∉ J
    · refine .inl ((hU' _).2 ⟨succ η, hη.succ, (mem_ultStage_iff hη.succ).2 ⟨⟨haω, ha⟩,
        .inr ⟨η, mem_succ_self η, .inr ⟨hc, ω, ?_, fun i hi => (mem_inter_iff.1 hi).2⟩⟩⟩⟩)
      refine ultStage_base hη (subset_refl _) (OD.omega p) (hJ.down _ (hJ.nat 0 zero_mem_ω) _
        (sdiff_omega_mem (OD.omega p)) fun i hi => ?_)
      rw [mem_sdiff_iff] at hi; exact absurd hi.1 hi.2
    · push Not at hc
      obtain ⟨b, hb, hbJ⟩ := hc
      have hbU := (hU' b).2 ⟨η, hη, hb⟩
      have hbp := (ultStage_sub hη hb).2
      have hi : b ∩ enum p η ∈ OD p := hK.inter_mem hbp ha
      have h₁ : (ω : M) \ (b ∩ enum p η) ∈ U := by
        refine hbase _ (sdiff_omega_mem hi) (fun i hi => (mem_sdiff_iff.1 hi).1) ?_
        refine hJ.down _ hbJ _ (sdiff_omega_mem (sdiff_omega_mem hi)) fun i hi => ?_
        simp only [mem_sdiff_iff] at hi
        by_contra h; exact hi.2 ⟨hi.1, h⟩
      refine .inr (hup _ (hinter _ hbU _ h₁) _ (sdiff_omega_mem ha)
        (fun i hi => (mem_sdiff_iff.1 hi).1) fun i hi => ?_)
      simp only [mem_inter_iff, mem_sdiff_iff] at hi ⊢
      exact ⟨hi.2.1, fun h => hi.2.2 ⟨hi.1, h⟩⟩
  · by_contra! hcon
    exact hnot a ha (hJ.down _ (hJ.nat m hm) _ (by
      obtain ⟨α, hα, ha⟩ := (hU' a).1 ha; exact (ultStage_sub hα ha).2) hcon)

end

end ADPlus
