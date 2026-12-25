import ADPlus.Sequences

/-!
# Wellorderable sets and images of the reals

`WO X` says that `X` has an injection into an ordinal. The class of these sets is closed under
products, unions and finite sequences (`WO.prod`, `WO.union`, `WO.finSeq`). Images of the set of
reals are closed under finite sequences (`IsRealImage.finSeq`), by finite choice. No choice
principle is used. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The values of a rank function form an initial segment of the ordinals. -/
lemma IsRankFunction.exists_eq {X E ρ : M} (hwf : WellFoundedOn X E) (h : IsRankFunction X E ρ)
    {x ξ : M} (hx : x ∈ X) (hξ : ξ ∈ ρ ‘ x) : ∃ y ∈ X, ρ ‘ y = ξ := by
  obtain ⟨S, hS⟩ := separation_exists X (fun y => ξ ∈ succ (ρ ‘ y)) (by clear * -; definability)
  obtain ⟨y, hy, hmin⟩ := hwf S (fun y hy => ((hS y).1 hy).1)
    ⟨x, (hS x).2 ⟨hx, mem_succ_iff.2 (.inr hξ)⟩⟩
  obtain ⟨hyX, hy'⟩ := (hS y).1 hy
  rcases mem_succ_iff.1 hy' with rfl | hy'
  · exact ⟨y, hyX, rfl⟩
  · obtain ⟨z, hz, hzy, hξz⟩ := ((h.2.2 y hyX).2 ξ).1 hy'
    exact absurd hzy (hmin z ((hS z).2 ⟨hz, hξz⟩))

lemma IsRankFunction.isOrdinal_range {X E ρ : M} (hwf : WellFoundedOn X E)
    (h : IsRankFunction X E ρ) : IsOrdinal (range ρ) := by
  have hf : ρ ∈ range ρ ^ X := h.2.1 ▸ h.1.mem_function
  have hval : ∀ ξ ∈ range ρ, ∃ x ∈ X, ρ ‘ x = ξ := fun ξ hξ => by
    obtain ⟨x, hx⟩ := mem_range_iff.1 hξ
    exact ⟨x, (mem_of_mem_functions hf hx).1, value_eq hf hx⟩
  refine IsOrdinal.of_transitive_of_isOrdinal ⟨fun ξ hξ ζ hζ => ?_⟩ fun ξ hξ => ?_
  · obtain ⟨x, hx, rfl⟩ := hval ξ hξ
    obtain ⟨y, hy, rfl⟩ := h.exists_eq hwf hx hζ
    exact value_mem hf hy
  · obtain ⟨x, hx, rfl⟩ := hval ξ hξ; exact (h.2.2 x hx).1

/-- `X` has an injection into an ordinal. -/
def WO (X : M) : Prop := ∃ γ : M, IsOrdinal γ ∧ ∃ i : M, ∀ x ∈ X, i ‘ x ∈ γ ∧
  ∀ y ∈ X, i ‘ x = i ‘ y → x = y

/-- A definable strict linear order on `X` in which nonempty subsets have least elements gives a
bijection of `X` with an ordinal. -/
theorem exists_orderType {X : M} (P : M → M → Prop) (hP : ℒₛₑₜ-relation P)
    (htot : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → P x y ∨ P y x)
    (hmin : ∀ S ⊆ X, (∃ x, x ∈ S) → ∃ z ∈ S, ∀ y ∈ S, ¬ P y z) :
    ∃ γ f : M, IsOrdinal γ ∧ f ∈ γ ^ X ∧ (∀ x ∈ X, ∀ y ∈ X, f ‘ x = f ‘ y → x = y) ∧
      ∀ ξ ∈ γ, ∃ x ∈ X, f ‘ x = ξ := by
  obtain ⟨E, hE⟩ := separation_exists (X ×ˢ X) (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧ P x y)
    (by clear * - hP; definability)
  have hE' : ∀ x y, ⟨x, y⟩ₖ ∈ E ↔ (x ∈ X ∧ y ∈ X) ∧ P x y := fun x y => by
    rw [hE, kpair_mem_iff]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩
    rintro ⟨x', y', h, h'⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact h'
  have hwf : WellFoundedOn X E := fun S hS hne => by
    obtain ⟨z, hz, h⟩ := hmin S hS hne
    exact ⟨z, hz, fun y hy hyz => h y hy ((hE' y z).1 hyz).2⟩
  obtain ⟨ρ, hρ⟩ := exists_rank hwf
  have hf : ρ ∈ range ρ ^ X := hρ.2.1 ▸ hρ.1.mem_function
  refine ⟨range ρ, ρ, hρ.isOrdinal_range hwf, hf, fun x hx y hy h => ?_, fun ξ hξ => ?_⟩
  · by_contra hne
    rcases htot x hx y hy hne with h' | h'
    · have := hρ.lt hy hx ((hE' _ _).2 ⟨⟨hx, hy⟩, h'⟩); rw [h] at this; exact mem_irrefl _ this
    · have := hρ.lt hx hy ((hE' _ _).2 ⟨⟨hy, hx⟩, h'⟩); rw [h] at this; exact mem_irrefl _ this
  · obtain ⟨x, hx⟩ := mem_range_iff.1 hξ
    exact ⟨x, (mem_of_mem_functions hf hx).1, value_eq hf hx⟩

/-- A least value of a definable function with ordinal values. -/
lemma exists_least_value {S : M} (F : M → M) (hF : ℒₛₑₜ-function₁ F) (ho : ∀ x ∈ S, IsOrdinal (F x))
    (hne : ∃ x, x ∈ S) : ∃ z ∈ S, ∀ y ∈ S, F y ∉ F z := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨α, ⟨-, ⟨z, hz, rfl⟩, hmin⟩, -⟩ := exists_least_ordinal (fun α => ∃ z ∈ S, α = F z)
    (by clear * - hF; definability) ⟨F x, ho x hx, x, hx, rfl⟩
  exact ⟨z, hz, fun y hy h => hmin _ h ⟨y, hy, rfl⟩⟩

lemma WO.orderType {X : M} (h : WO X) : ∃ γ f : M, IsOrdinal γ ∧ f ∈ γ ^ X ∧
    (∀ x ∈ X, ∀ y ∈ X, f ‘ x = f ‘ y → x = y) ∧ ∀ ξ ∈ γ, ∃ x ∈ X, f ‘ x = ξ := by
  obtain ⟨γ, hγ, i, hi⟩ := h
  have ho : ∀ x ∈ X, IsOrdinal (i ‘ x) := fun x hx => IsOrdinal.of_mem (hi x hx).1
  refine exists_orderType (fun x y => i ‘ x ∈ i ‘ y) (by clear * -; definability)
    (fun x hx y hy hne => ?_) fun S hS hne =>
      exists_least_value (fun x => i ‘ x)
        (by clear * -; definability) (fun x hx => ho x (hS x hx)) hne
  have := ho x hx
  have := ho y hy
  rcases IsOrdinal.mem_trichotomy (α := i ‘ x) (β := i ‘ y) with h | h | h
  · exact .inl h
  · exact absurd ((hi x hx).2 y hy h) hne
  · exact .inr h

lemma WO.of_orderType {X : M} (h : ∃ γ f : M, IsOrdinal γ ∧ f ∈ γ ^ X ∧
    (∀ x ∈ X, ∀ y ∈ X, f ‘ x = f ‘ y → x = y) ∧ ∀ ξ ∈ γ, ∃ x ∈ X, f ‘ x = ξ) : WO X := by
  obtain ⟨γ, f, hγ, hf, hi, -⟩ := h
  exact ⟨γ, hγ, f, fun x hx => ⟨value_mem hf hx, hi x hx⟩⟩

lemma WO.ordinal {γ : M} (hγ : IsOrdinal γ) : WO γ := by
  have hid := identity_mem_function γ
  have hv : ∀ x ∈ γ, (identity γ) ‘ x = x := fun x hx =>
    value_eq hid (kpair_mem_identity_iff.2 ⟨hx, rfl⟩)
  exact ⟨γ, hγ, identity γ, fun x hx => ⟨by rwa [hv x hx], fun y hy h => by
    rwa [hv x hx, hv y hy] at h⟩⟩

lemma WO.mono {X Y : M} (h : WO Y) (hXY : X ⊆ Y) : WO X := by
  obtain ⟨γ, hγ, i, hi⟩ := h
  exact ⟨γ, hγ, i, fun x hx => ⟨(hi x (hXY x hx)).1, fun y hy => (hi x (hXY x hx)).2 y (hXY y hy)⟩⟩

lemma WO.of_injection {X Z : M} (hZ : WO Z) (F : M → M) (hF : ℒₛₑₜ-function₁ F)
    (h : ∀ x ∈ X, F x ∈ Z ∧ ∀ y ∈ X, F x = F y → x = y) : WO X := by
  obtain ⟨γ, hγ, i, hi⟩ := hZ
  obtain ⟨f, hf⟩ := exists_graph' X (fun x => i ‘ (F x)) (by clear * - hF; definability)
  refine ⟨γ, hγ, f, fun x hx => ⟨?_, fun y hy hxy => ?_⟩⟩
  · rw [hf x hx]; exact (hi _ (h x hx).1).1
  · rw [hf x hx, hf y hy] at hxy
    exact (h x hx).2 y hy ((hi _ (h x hx).1).2 _ (h y hy).1 hxy)

/-- Products of wellorderable sets are wellorderable. -/
theorem WO.prod {X Y : M} (hX : WO X) (hY : WO Y) : WO (X ×ˢ Y) := by
  obtain ⟨γ, hγ, i, hi⟩ := hX
  obtain ⟨δ, hδ, j, hj⟩ := hY
  refine .of_orderType (exists_orderType (fun p q => i ‘ (kpair.π₁ p) ∈ i ‘ (kpair.π₁ q) ∨
    (kpair.π₁ p = kpair.π₁ q ∧ j ‘ (kpair.π₂ p) ∈ j ‘ (kpair.π₂ q)))
    (by clear * -; definability) (fun p hp q hq hne => ?_) fun S hS hne => ?_)
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 hp
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_prod_iff.1 hq
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    have := IsOrdinal.of_mem (hi x hx).1
    have := IsOrdinal.of_mem (hi x' hx').1
    have := IsOrdinal.of_mem (hj y hy).1
    have := IsOrdinal.of_mem (hj y' hy').1
    rcases IsOrdinal.mem_trichotomy (α := i ‘ x) (β := i ‘ x') with h | h | h
    · exact .inl (.inl h)
    · obtain rfl := (hi x hx).2 x' hx' h
      rcases IsOrdinal.mem_trichotomy (α := j ‘ y) (β := j ‘ y') with h | h | h
      · exact .inl (.inr ⟨rfl, h⟩)
      · obtain rfl := (hj y hy).2 y' hy' h; exact absurd rfl hne
      · exact .inr (.inr ⟨rfl, h⟩)
    · exact .inr (.inl h)
  · have hSX : ∀ p ∈ S, kpair.π₁ p ∈ X ∧ kpair.π₂ p ∈ Y := fun p hp => by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (hS p hp); simp [hx, hy]
    obtain ⟨p, hp, hpm⟩ := exists_least_value (S := S) (fun p => i ‘ (kpair.π₁ p))
      (by clear * -; definability) (fun p hp => IsOrdinal.of_mem (hi _ (hSX p hp).1).1) hne
    obtain ⟨S', hS'⟩ := separation_exists S (fun q => kpair.π₁ q = kpair.π₁ p)
      (by clear * -; definability)
    obtain ⟨q, hq, hqm⟩ := exists_least_value (S := S') (fun p => j ‘ (kpair.π₂ p))
      (by clear * -; definability)
      (fun q hq => IsOrdinal.of_mem (hj _ (hSX q ((hS' q).1 hq).1).2).1) ⟨p, (hS' p).2 ⟨hp, rfl⟩⟩
    obtain ⟨hqS, hqp⟩ := (hS' q).1 hq
    refine ⟨q, hqS, fun r hr h => ?_⟩
    rcases h with h | ⟨h, h'⟩
    · exact hpm r hr (hqp ▸ h)
    · exact hqm r ((hS' r).2 ⟨hr, h.trans hqp⟩) h'

theorem WO.union {X Y : M} (hX : WO X) (hY : WO Y) : WO (X ∪ Y) := by
  classical
  obtain ⟨γ, hγ, i, hi⟩ := hX
  obtain ⟨δ, hδ, j, hj⟩ := hY
  have hγδ : WO (γ ∪ δ) := by
    rcases IsOrdinal.subset_or_supset γ δ with h | h
    · exact (WO.ordinal hδ).mono fun x hx => (mem_union_iff.1 hx).elim (h x) id
    · exact (WO.ordinal hγ).mono fun x hx => (mem_union_iff.1 hx).elim id (h x)
  have h01 : (0 : M) ≠ 1 := FFL.FirstOrder.SetTheory.zero_ne_one
  refine ((WO.ordinal IsOrdinal.ω).prod hγδ).of_injection
    (fun x => if x ∈ X then ⟨0, i ‘ x⟩ₖ else ⟨1, j ‘ x⟩ₖ) ?_ fun x hx => ⟨?_, fun y hy h => ?_⟩
  · change ℒₛₑₜ-relation (fun y x : M => y = if x ∈ X then ⟨0, i ‘ x⟩ₖ else ⟨1, j ‘ x⟩ₖ)
    simp only [eq_ite_iff]
    clear * -; definability
  · have hx := mem_union_iff.1 hx
    split_ifs with hxX
    · simp [(hi x hxX).1]
    · simp [(hj x (hx.resolve_left hxX)).1]
  · have hx := mem_union_iff.1 hx
    have hy := mem_union_iff.1 hy
    split_ifs at h with h₁ h₂ h₂
    · exact (hi x h₁).2 y h₂ (kpair_iff.1 h).2
    · exact absurd (kpair_iff.1 h).1 h01
    · exact absurd (kpair_iff.1 h).1.symm h01
    · exact (hj x (hx.resolve_left h₁)).2 y (hy.resolve_left h₂) (kpair_iff.1 h).2

/-- Shorter sequences come first; sequences of the same length are ordered by the first difference.
-/
def SeqLT (i s t : M) : Prop := domain s ∈ domain t ∨
  (domain s = domain t ∧ ∃ k ∈ domain s, s ↾ k = t ↾ k ∧ i ‘ (s ‘ k) ∈ i ‘ (t ‘ k))

instance : ℒₛₑₜ-relation₃[M] SeqLT := by unfold SeqLT; definability

lemma seqLT_tot {X γ i : M} (hγ : IsOrdinal γ)
    (hi : ∀ x ∈ X, i ‘ x ∈ γ ∧ ∀ y ∈ X, i ‘ x = i ‘ y → x = y) :
    ∀ s ∈ finSeq X, ∀ t ∈ finSeq X, s ≠ t → SeqLT i s t ∨ SeqLT i t s := by
  intro s hs t ht hne
  obtain ⟨hn, hs⟩ := mem_finSeq_iff'.1 hs
  obtain ⟨hm, ht⟩ := mem_finSeq_iff'.1 ht
  have hno : IsOrdinal (domain s) := IsOrdinal.nat hn
  have hmo : IsOrdinal (domain t) := IsOrdinal.nat hm
  rcases IsOrdinal.mem_trichotomy (α := domain s) (β := domain t) with h | h | h
  · exact .inl (.inl h)
  · rw [← h] at ht
    obtain ⟨S, hS⟩ := separation_exists (domain s) (fun k => s ‘ k ≠ t ‘ k)
      (by clear * -; definability)
    have hex : ∃ k, k ∈ S := by
      by_contra! hcon
      exact hne (seq_ext hs ht fun k hk => by
        by_contra h'; exact hcon k ((hS k).2 ⟨hk, h'⟩))
    obtain ⟨k, hk, hmin⟩ := exists_least_value (S := S) (fun k => k) (by definability)
      (fun k hk => IsOrdinal.of_mem ((hS k).1 hk).1) hex
    obtain ⟨hkn, hk⟩ := (hS k).1 hk
    have hks : k ⊆ domain s := hno.transitive _ hkn
    have hr : s ↾ k = t ↾ k := seq_ext (restrict_mem_function' hs hks)
      (restrict_mem_function' ht hks)
      fun l hl => by
        rw [value_restrict' hs hks hl, value_restrict' ht hks hl]
        by_contra h'
        exact hmin l ((hS l).2 ⟨hks l hl, h'⟩) hl
    have hsk := hi _ (value_mem hs hkn)
    have htk := hi _ (value_mem ht hkn)
    have := IsOrdinal.of_mem hsk.1
    have := IsOrdinal.of_mem htk.1
    rcases IsOrdinal.mem_trichotomy (α := i ‘ (s ‘ k)) (β := i ‘ (t ‘ k)) with h' | h' | h'
    · exact .inl (.inr ⟨h, k, hkn, hr, h'⟩)
    · exact absurd (hsk.2 _ (value_mem ht hkn) h') hk
    · exact .inr (.inr ⟨h.symm, k, h ▸ hkn, hr.symm, h'⟩)
  · exact .inr (.inl h)

lemma seqLT_min {X γ i : M} (hγ : IsOrdinal γ) (hi : ∀ x ∈ X, i ‘ x ∈ γ) :
    ∀ S ⊆ finSeq X, (∃ x, x ∈ S) → ∃ z ∈ S, ∀ y ∈ S, ¬ SeqLT i y z := by
  intro S hS hne
  have hS₁ : ∀ s ∈ S, domain s ∈ (ω : M) ∧ s ∈ X ^ domain s :=
    fun s hs => mem_finSeq_iff'.1 (hS s hs)
  obtain ⟨p, hp, hpm⟩ := exists_least_value (S := S) (fun s => domain s)
    (by clear * -; definability)
    (fun s hs => IsOrdinal.nat (hS₁ s hs).1) hne
  obtain ⟨S', hS'⟩ := separation_exists S (fun s => domain s = domain p)
    (by clear * -; definability)
  have hS₂ : ∀ s ∈ S', s ∈ X ^ domain p := fun s hs => by
    obtain ⟨h, h'⟩ := (hS' s).1 hs; exact h' ▸ (hS₁ s h).2
  have hpo : IsOrdinal (domain p) := IsOrdinal.nat (hS₁ p hp).1
  -- a sequence that is minimal below length `k`
  have key : ∀ k ∈ (ω : M), k ⊆ domain p → ∃ s ∈ S', ∀ t ∈ S', ∀ l ∈ k, t ↾ l = s ↾ l →
      i ‘ (t ‘ l) ∉ i ‘ (s ‘ l) := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro _; exact ⟨p, (hS' p).2 ⟨hp, rfl⟩, fun t _ l hl => by simp [zero_def] at hl⟩
    · intro k hk ih hkp
      have hkp' : k ∈ domain p := hkp k (mem_succ_self k)
      have hks : k ⊆ domain p := hpo.transitive _ hkp'
      obtain ⟨s, hs, hsm⟩ := ih hks
      obtain ⟨S'', hS''⟩ := separation_exists S' (fun t => t ↾ k = s ↾ k)
        (by clear * -; definability)
      obtain ⟨t, ht, htm⟩ := exists_least_value (S := S'') (fun t => i ‘ (t ‘ k))
        (by clear * -; definability) (fun t ht => IsOrdinal.of_mem
          (hi _ (value_mem (hS₂ t ((hS'' t).1 ht).1) hkp'))) ⟨s, (hS'' s).2 ⟨hs, rfl⟩⟩
      obtain ⟨htS, htk⟩ := (hS'' t).1 ht
      refine ⟨t, htS, fun q hq l hl hql => ?_⟩
      rcases mem_succ_iff.1 hl with rfl | hl
      · exact htm q ((hS'' q).2 ⟨hq, hql.trans htk⟩)
      · have hko : IsOrdinal k := IsOrdinal.nat hk
        have h₁ : t ‘ l = s ‘ l := by
          rw [← value_restrict' (hS₂ t htS) hks hl, htk, value_restrict' (hS₂ s hs) hks hl]
        have h₂ : t ↾ l = s ↾ l := by
          rw [← restrict_restrict_of_subset (hko.transitive _ hl), htk,
            restrict_restrict_of_subset (hko.transitive _ hl)]
        rw [h₁]; exact hsm q hq l hl (hql.trans h₂)
  obtain ⟨s, hs, hsm⟩ := key _ (hS₁ p hp).1 (subset_refl _)
  obtain ⟨hsS, hsd⟩ := (hS' s).1 hs
  refine ⟨s, hsS, fun t ht hlt => ?_⟩
  rcases hlt with h | ⟨h, k, hk, hr, h'⟩
  · exact hpm t ht (hsd ▸ h)
  · exact hsm t ((hS' t).2 ⟨ht, h.trans hsd⟩) k (hsd ▸ h ▸ hk) hr h'

/-- `X^{<ω}` is wellorderable if `X` is. -/
theorem WO.finSeq {X : M} (hX : WO X) : WO (finSeq X) := by
  obtain ⟨γ, hγ, i, hi⟩ := hX
  exact .of_orderType (exists_orderType (SeqLT i) (by clear * -; definability) (seqLT_tot hγ hi)
    (seqLT_min hγ fun x hx => (hi x hx).1))

/-- `X^{<ω}` is a real image if `X` is. -/
theorem IsRealImage.finSeq {X : M} (hX : IsRealImage X) : IsRealImage (finSeq X) := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨g, hg, hgd, hgr⟩ := hX
  -- choose finitely many codes, by induction
  have key : ∀ n ∈ (ω : M), ∀ s ∈ X ^ n, ∃ h ∈ ((ω : M) ^ (ω : M)) ^ n, ∀ k ∈ n,
      ⟨h ‘ k, s ‘ k⟩ₖ ∈ g := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro s _
      exact ⟨∅, mem_function.intro (by simp) (by simp [zero_def]),
        fun k hk => by simp [zero_def] at hk⟩
    · intro n hn ih s hs
      have hsub : n ⊆ succ n := by simp
      obtain ⟨h, hh, hhs⟩ := ih _ (restrict_mem_function' hs hsub)
      obtain ⟨a, ha⟩ := mem_range_iff.1 (hgr _ (value_mem hs (mem_succ_self n)))
      have haR := hgd a (mem_domain_of_kpair_mem ha)
      have h' := append_mem_function hh haR
      refine ⟨append h a, h', fun k hk => ?_⟩
      rcases mem_succ_iff.1 hk with rfl | hk
      · rwa [append_value hh haR]
      · rw [← value_restrict' h' hsub hk, append_restrict hh haR]
        have := hhs k hk
        rwa [value_restrict' hs hsub hk] at this
  -- the real `z` codes the length and the sequence of codes
  refine .of_rel (fun z s => ∃ n ∈ (ω : M), (nth j z 0) ‘ 0 = n ∧ s ∈ X ^ n ∧
    ∀ k ∈ n, ⟨nth j (nth j z 1) k, s ‘ k⟩ₖ ∈ g) (by clear * -; definability) ?_ fun s hs => ?_
  · rintro z - s t ⟨n, -, rfl, hs, hs'⟩ ⟨m, -, rfl, ht, ht'⟩
    exact seq_ext hs ht fun k hk => IsFunction.unique (hs' k hk) (ht' k hk)
  · obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 hs
    obtain ⟨h, hh, hhs⟩ := key n hn s hs
    obtain ⟨p, hp, hpn⟩ := exists_extension hn hh (identity_mem_function (ω : M))
    obtain ⟨y, hy, hyp⟩ := exists_code hj hp
    obtain ⟨c, hc, hcr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n)
      (by definability) fun _ _ => hn
    obtain ⟨z, hz, h₀, h₁, -⟩ := exists_code₃ hj hc hy hy
    refine ⟨z, hz, n, hn, by rw [h₀]; exact value_eq hc ((hcr _ _).2 ⟨zero_mem_ω, rfl⟩), hs,
      fun k hk => ?_⟩
    rw [h₁, hyp k (subset_omega_of_mem n hn k hk), ← value_restrict hp hn hk, hpn]
    exact hhs k hk

lemma IsRealImage.prod {X Y : M} (hX : IsRealImage X) (hY : IsRealImage Y) : IsRealImage (X ×ˢ Y) :=
  hX.image₂ hY (fun x y => ⟨x, y⟩ₖ) (by definability) fun z hz => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 hz
    exact ⟨x, hx, y, hy, rfl⟩

end ADPlus
