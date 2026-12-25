import ADPlus.TraceDecoding

/-!
# Embeddings of the space of reals

A real `H` codes a sequence of sets of finite sequences, `dset c H n = {s : H(c(s⌢n)) = 1}`. It
defines a monotone map on finite sequences: `∅` is mapped to `∅`, and if `s` of length `n` is
mapped to `t`, then `s⌢i` is mapped to an extension of `t⌢i` that belongs to `dset c H n` if this
set is dense; the extension with the least code is chosen. For a real `z` let `emb c H z` be the
union of the values of this map at the initial segments of `z`. For every real `H` the operation
`emb c H` is continuous and injective, and its values meet all dense sets `dset c H n`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The `n`-th set of finite sequences coded by `H`. -/
noncomputable def dset (c H n : M) : M := {s ∈ finSeq (ω : M) ; H ‘ (c ‘ (append s n)) = 1}

lemma mem_dset_iff {c H n s : M} : s ∈ dset c H n ↔
    s ∈ finSeq (ω : M) ∧ H ‘ (c ‘ (append s n)) = 1 := by
  rw [dset, mem_sep_iff]

instance dset.kdefinable {K : Set M} : KFun₃ K (dset : M → M → M → M) := by
  have : KDef₄ K (fun a c H n : M => ∀ s, s ∈ a ↔ s ∈ finSeq (ω : M) ∧
    H ‘ (c ‘ (append s n)) = 1) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_dset_iff]
  exact Iff.rfl

def IsDenseSet (D : M) : Prop := ∀ r ∈ finSeq (ω : M), ∃ t ∈ D, t ∈ finSeq (ω : M) ∧ r ⊆ t

instance IsDenseSet.kdefinable {K : Set M} : KDef₁ K (IsDenseSet : M → Prop) := by
  unfold IsDenseSet; kdefinability

/-- `t` extends `r`, and belongs to `D` if `D` is dense. -/
def ExtIn (D r t : M) : Prop := (t ∈ finSeq (ω : M) ∧ r ⊆ t) ∧ (IsDenseSet D → t ∈ D)

instance ExtIn.kdefinable {K : Set M} : KDef₃ K (ExtIn : M → M → M → Prop) := by
  unfold ExtIn; kdefinability

/-- The extension with the least code. -/
noncomputable def extIn (c D r : M) : M := the fun t => ExtIn D r t ∧
  ∀ t' ∈ finSeq (ω : M), ExtIn D r t' → c ‘ t' ∉ c ‘ t

instance extIn.kdefinable {K : Set M} : KFun₃ K (extIn : M → M → M → M) :=
  KFun.the (P := fun v t => ExtIn (v 1) (v 2) t ∧
    ∀ t' ∈ finSeq (ω : M), ExtIn (v 1) (v 2) t' → (v 0) ‘ t' ∉ (v 0) ‘ t) (by kdefinability)

instance extIn.definable : ℒₛₑₜ-function₃[M] extIn := KDef.definable (K := (∅ : Set M))
    inferInstance

instance dset.definable : ℒₛₑₜ-function₃[M] dset := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma extIn_spec {c D r : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
    (hr : r ∈ finSeq (ω : M)) : ExtIn D r (extIn c D r) := by
  have hex : ∃ t, ExtIn D r t := by
    by_cases hD : IsDenseSet D
    · obtain ⟨t, ht, htf, hrt⟩ := hD r hr; exact ⟨t, ⟨htf, hrt⟩, fun _ => ht⟩
    · exact ⟨r, ⟨hr, subset_refl _⟩, fun h => absurd h hD⟩
  obtain ⟨T, hT⟩ := separation_exists (finSeq (ω : M)) (ExtIn D r) (by
    have : ℒₛₑₜ-relation₃[M] ExtIn := KDef.definable (K := (∅ : Set M)) inferInstance
    clear * - this; definability)
  obtain ⟨t₀, ht₀⟩ := hex
  obtain ⟨t, ht, hmin⟩ := exists_least_value (S := T) (fun t => c ‘ t) (by clear * -; definability)
    (fun t ht => IsOrdinal.nat (value_mem hc ((hT t).1 ht).1)) ⟨t₀, (hT _).2 ⟨ht₀.1.1, ht₀⟩⟩
  obtain ⟨htf, ht'⟩ := (hT t).1 ht
  have hmin' : ∀ t' ∈ finSeq (ω : M), ExtIn D r t' → c ‘ t' ∉ c ‘ t := fun t' h₁ h₂ =>
    hmin t' ((hT _).2 ⟨h₁, h₂⟩)
  have : extIn c D r = t := the_eq ⟨ht', hmin'⟩ fun z ⟨hz, hzm⟩ => by
    have h₁ := hmin' z hz.1.1 hz
    have h₂ := hzm t htf ht'
    have := IsOrdinal.nat (value_mem hc hz.1.1); have := IsOrdinal.nat (value_mem hc htf)
    refine hci z hz.1.1 t htf ?_
    rcases IsOrdinal.mem_trichotomy (α := c ‘ z) (β := c ‘ t) with h | h | h
    exacts [absurd h h₁, h, absurd h h₂]
  rw [this]; exact ht'

/-- `Y` is the sequence of the values of the map coded by `H` at the initial segments of `z`. -/
def IsEmb (c H z Y : M) : Prop := (Y ∈ finSeq (ω : M) ^ (ω : M) ∧ Y ‘ 0 = ∅) ∧
  ∀ k ∈ (ω : M), Y ‘ (succ k) = extIn c (dset c H k) (append (Y ‘ k) (z ‘ k))

instance IsEmb.kdefinable {K : Set M} : KDef₄ K (IsEmb : M → M → M → M → Prop) := by
  unfold IsEmb; kdefinability

instance IsEmb.definable : ℒₛₑₜ-relation₄[M] IsEmb := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- The embedding coded by `H`. -/
noncomputable def emb (c H z : M) : M := {p ∈ (ω : M) ×ˢ (ω : M) ; ∃ Y, IsEmb c H z Y ∧
  ∃ k ∈ (ω : M), p ∈ Y ‘ k}

lemma mem_emb_iff {c H z p : M} : p ∈ emb c H z ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ Y, IsEmb c H z Y ∧
    ∃ k ∈ (ω : M), p ∈ Y ‘ k := by rw [emb, mem_sep_iff]

instance emb.kdefinable {K : Set M} : KFun₃ K (emb : M → M → M → M) := by
  have : KDef₄ K (fun a c H z : M => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ Y, IsEmb c H z Y ∧
    ∃ k ∈ (ω : M), p ∈ Y ‘ k) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_emb_iff]
  exact Iff.rfl

instance emb.definable : ℒₛₑₜ-function₃[M] emb := KDef.definable (K := (∅ : Set M)) inferInstance

section
variable {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
  (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
include hc hci

lemma exists_isEmb {H z : M} (hz : z ∈ (ω : M) ^ (ω : M)) : ∃ Y, IsEmb c H z Y := by
  obtain ⟨Y, hY, h₀, hs⟩ := exists_natRec (X := finSeq (ω : M))
    (fun k t => extIn c (dset c H k) (append t (z ‘ k))) (by clear * -; definability)
    (empty_mem_finSeq _) fun k hk t ht =>
      (extIn_spec hc hci (append_fs ht (value_mem hz hk)).1).1.1
  exact ⟨Y, ⟨hY, h₀⟩, hs⟩

/-- The next value extends the previous one by the next digit of `z`. -/
lemma IsEmb.step {H z Y k : M} (hz : z ∈ (ω : M) ^ (ω : M)) (h : IsEmb c H z Y)
    (hk : k ∈ (ω : M)) : ExtIn (dset c H k) (append (Y ‘ k) (z ‘ k)) (Y ‘ (succ k)) := by
  rw [h.2 k hk]
  exact extIn_spec hc hci (append_fs (value_mem h.1.1 hk) (value_mem hz hk)).1

lemma IsEmb.long {H z Y : M} (hz : z ∈ (ω : M) ^ (ω : M)) (h : IsEmb c H z Y) :
    ∀ k ∈ (ω : M), k ⊆ domain (Y ‘ k) := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact fun i hi => absurd hi not_mem_empty
  · intro k hk ih i hi
    have hs := (h.step hc hci hz hk).1.2
    have hdom : domain (append (Y ‘ k) (z ‘ k)) = succ (domain (Y ‘ k)) :=
      domain_eq_of_mem_function (append_mem_function (fs_dom (value_mem h.1.1 hk)).2
        (value_mem hz hk))
    refine domain_mono hs i ?_
    rw [hdom]
    have h₁ := IsOrdinal.nat hk; have h₂ := IsOrdinal.nat (fs_dom (value_mem h.1.1 hk)).1
    rcases mem_succ_iff.1 hi with rfl | hi
    · rcases IsOrdinal.subset_iff.1 ih with h | h
      · rw [← h]; exact mem_succ_self _
      · exact mem_succ_iff.2 (.inr h)
    · exact mem_succ_iff.2 (.inr (ih i hi))

omit hc hci in
/-- Embeddings of reals that agree below `n` have the same first values. -/
lemma IsEmb.agree {H z z' Y Y' n : M} (h : IsEmb c H z Y) (h' : IsEmb c H z' Y')
    (hzz : ∀ i ∈ n, z ‘ i = z' ‘ i) : ∀ k ∈ (ω : M), k ⊆ n → Y ‘ k = Y' ‘ k := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro _; rw [h.1.2, h'.1.2]
  · intro k hk ih hkn
    rw [h.2 k hk, h'.2 k hk, ih fun i hi => hkn i (mem_succ_iff.2 (.inr hi)),
      hzz k (hkn k (mem_succ_self k))]

/-- The value `emb c H z` is a real that extends all `Y(k)`. -/
lemma IsEmb.spec {H z Y : M} (hz : z ∈ (ω : M) ^ (ω : M)) (h : IsEmb c H z Y) :
    emb c H z ∈ (ω : M) ^ (ω : M) ∧ ∀ k ∈ (ω : M), Y ‘ k ⊆ emb c H z := by
  obtain ⟨r, hr, hrY⟩ := exists_real_of_seq h.1.1 fun k hk =>
    subset_trans (append_sub _ _) (h.step hc hci hz hk).1.2
  have huniq : ∀ Y', IsEmb c H z Y' → ∀ k ∈ (ω : M), Y' ‘ k = Y ‘ k := fun Y' h' k hk =>
    IsEmb.agree h' h (fun _ _ => rfl) k hk (subset_refl _)
  have : emb c H z = r := by
    ext p
    rw [mem_emb_iff]
    constructor
    · rintro ⟨-, Y', h', k, hk, hp⟩; exact hrY k hk p (huniq Y' h' k hk ▸ hp)
    · intro hp
      have hpω := subset_prod_of_mem_function hr p hp
      obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.1 hpω
      have hi' := ω_succ_closed hi
      have hd := h.long hc hci hz _ hi' i (mem_succ_self i)
      have := kpair_value_mem (fs_dom (value_mem h.1.1 hi')).2 hd
      refine ⟨hpω, Y, h, _, hi', ?_⟩
      rw [← value_eq hr hp, value_eq hr (hrY _ hi' _ this)]; exact this
  rw [this]; exact ⟨hr, hrY⟩

lemma emb_mem {H z : M} (hz : z ∈ (ω : M) ^ (ω : M)) : emb c H z ∈ (ω : M) ^ (ω : M) := by
  obtain ⟨Y, h⟩ := exists_isEmb hc hci (H := H) hz; exact (h.spec hc hci hz).1

/-- **The embedding is continuous.** -/
theorem emb_contFn (H : M) : ContFn (emb c H) := by
  refine ⟨fun z hz => emb_mem hc hci hz, fun z hz n hn => ⟨succ n, ω_succ_closed hn, fun z' hz' e =>
    ?_⟩⟩
  have hn' := ω_succ_closed hn
  obtain ⟨Y, h⟩ := exists_isEmb hc hci (H := H) hz
  obtain ⟨Y', h'⟩ := exists_isEmb hc hci (H := H) hz'
  have hY := IsEmb.agree h' h (fun i hi => agree_of_restrict_eq hz' hz hn' e hi) _ hn'
    (subset_refl _)
  have hp := kpair_value_mem (fs_dom (value_mem h.1.1 hn')).2
    (h.long hc hci hz _ hn' n (mem_succ_self n))
  obtain ⟨h₁, h₂⟩ := h.spec hc hci hz
  obtain ⟨h₃, h₄⟩ := h'.spec hc hci hz'
  rw [value_eq h₁ (h₂ _ hn' _ hp), value_eq h₃ (h₄ _ hn' _ (hY ▸ hp)), hY]

/-- **The embedding is injective.** -/
theorem emb_inj {H z z' : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hz' : z' ∈ (ω : M) ^ (ω : M))
    (he : emb c H z = emb c H z') : z = z' := by
  obtain ⟨Y, h⟩ := exists_isEmb hc hci (H := H) hz
  obtain ⟨Y', h'⟩ := exists_isEmb hc hci (H := H) hz'
  obtain ⟨h₁, h₂⟩ := h.spec hc hci hz
  obtain ⟨-, h₄⟩ := h'.spec hc hci hz'
  -- the digit `z(k)` is the digit of the embedding at the place `|Y(k)|`
  have hdig : ∀ {z Y}, z ∈ (ω : M) ^ (ω : M) → IsEmb c H z Y → ∀ k ∈ (ω : M),
      ⟨domain (Y ‘ k), z ‘ k⟩ₖ ∈ Y ‘ (succ k) := fun hz h k hk => by
    refine (h.step hc hci hz hk).1.2 _ ?_
    rw [append]; exact mem_insert.2 (.inl rfl)
  have key : ∀ n ∈ (ω : M), ∀ i ∈ n, z ‘ i = z' ‘ i := by
    apply naturalNumber_induction
    · clear * -; definability
    · exact fun i hi => absurd hi not_mem_empty
    · intro n hn ih i hi
      rcases mem_succ_iff.1 hi with rfl | hi
      · have hY := IsEmb.agree h h' ih _ hn (subset_refl _)
        have hn' := ω_succ_closed hn
        have e₁ := value_eq h₁ (h₂ _ hn' _ (hdig hz h i hn))
        have e₂ := value_eq h₁ (he ▸ h₄ _ hn' _ (hdig hz' h' i hn))
        rw [← e₁, ← e₂, hY]
      · exact ih i hi
  exact play_ext hz hz' fun n hn => key _ (ω_succ_closed hn) n (mem_succ_self n)

/-- **The values of the embedding meet all dense sets coded by `H`.** -/
theorem emb_meets {H z n : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M))
    (hD : IsDenseSet (dset c H n)) : ∃ k ∈ (ω : M), (emb c H z) ↾ k ∈ dset c H n := by
  obtain ⟨Y, h⟩ := exists_isEmb hc hci (H := H) hz
  obtain ⟨h₁, h₂⟩ := h.spec hc hci hz
  have hn' := ω_succ_closed hn
  obtain ⟨hd, hYd⟩ := fs_dom (value_mem h.1.1 hn')
  refine ⟨_, hd, ?_⟩
  rw [(subset_iff_restrict hYd h₁ hd).1 (h₂ _ hn')]
  exact (h.step hc hci hz hn).2 hD

end

end ADPlus
