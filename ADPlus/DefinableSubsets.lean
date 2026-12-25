import ADPlus.AlgebraCalculus

/-!
# The number of definable sets of reals

`IsCut.exists_injection_OD`: let `lam` be the cut of the class `K` and `OD p ⊆ K`. Then the set of
all sets of reals in `OD p` has an injection into `lam`. Order these sets by their Wadge rank and
then by their least index in `OD p`. The order type of the predecessors of `B` is an image of the
reals under a map in `K`, since every set of reals of rank at most that of `B` is a preimage of `B`
or of its complement under a coded continuous function. So it is less than `lam`.
-/

universe u
namespace ADPlus
open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation
variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- The order by Wadge rank, and by the least index for sets of the same rank. -/
def RankIdxLT (ρ p B' B : M) : Prop := ρ ‘ B' ∈ ρ ‘ B ∨
  (ρ ‘ B' = ρ ‘ B ∧ odIdx p B' ∈ odIdx p B)

instance RankIdxLT.kdefinable {K : Set M} : KDef₄ K (RankIdxLT : M → M → M → M → Prop) := by
  unfold RankIdxLT; kdefinability
instance RankIdxLT.definable : ℒₛₑₜ-relation₄[M] RankIdxLT := KDef.definable (K := (∅ : Set M))
  inferInstance

namespace IsCut
variable {ρ lam p : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
  (hDC : DCReal M) (hp : OD p ⊆ K)

/-- `f` is the rank function of the order `RankIdxLT` on the set `Z` of all sets of reals in `OD p`.
-/
structure IsRankIdx (ρ p Z E f : M) : Prop where
  mem : ∀ B, B ∈ Z ↔ B ⊆ (ω : M) ^ (ω : M) ∧ B ∈ OD p
  rel : ∀ B' B, ⟨B', B⟩ₖ ∈ E ↔ (B' ∈ Z ∧ B ∈ Z) ∧ RankIdxLT ρ p B' B
  wf : WellFoundedOn Z E
  rank : IsRankFunction Z E f

include h in
lemma rankIdx_trichotomy {B B' : M} (hB : B ⊆ (ω : M) ^ (ω : M)) (hB' : B' ⊆ (ω : M) ^ (ω : M))
    (hBp : B ∈ OD p) (hBp' : B' ∈ OD p) : B = B' ∨ RankIdxLT ρ p B B' ∨ RankIdxLT ρ p B' B := by
  have := h.rk.isOrdinal hB
  have := h.rk.isOrdinal hB'
  have := odIdx_ordinal p B
  have := odIdx_ordinal p B'
  rcases IsOrdinal.mem_trichotomy (α := ρ ‘ B) (β := ρ ‘ B') with h₁ | h₁ | h₁
  · exact .inr (.inl (.inl h₁))
  · rcases IsOrdinal.mem_trichotomy (α := odIdx p B) (β := odIdx p B') with h₂ | h₂ | h₂
    · exact .inr (.inl (.inr ⟨h₁, h₂⟩))
    · exact .inl (odIdx_inj hBp hBp' h₂)
    · exact .inr (.inr (.inr ⟨h₁.symm, h₂⟩))
  · exact .inr (.inr (.inl h₁))

include h hK hM hAD hDC hp in
lemma exists_isRankIdx : ∃ Z E, ∃ f ∈ K, IsRankIdx ρ p Z E f := by
  have hpK := hp (self_mem_OD p)
  have hρK : ρ ∈ K := hK.closed.mem_of_unique (P := IsWRk) inferInstance h.rk
    fun ρ' h' => h'.eq hM hAD hDC h.rk
  obtain ⟨Z, hZK, hZ⟩ := hK.closed.sep_mem (P := fun B => B ∈ OD p)
    (by clear * - hpK; kdefinability) (powerReals_mem hK.closed)
  have hZ' : ∀ B, B ∈ Z ↔ B ⊆ (ω : M) ^ (ω : M) ∧ B ∈ OD p := fun B => by rw [hZ, mem_power_iff]
  obtain ⟨E, hEK, hE⟩ := hK.closed.sep_mem
    (P := fun z => RankIdxLT ρ p (kpair.π₁ z) (kpair.π₂ z))
    (by clear * - hpK hρK; kdefinability) (hK.closed.prod_mem hZK hZK)
  have hE' : ∀ B' B, ⟨B', B⟩ₖ ∈ E ↔ (B' ∈ Z ∧ B ∈ Z) ∧ RankIdxLT ρ p B' B := fun B' B => by
    rw [hE, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hwf : WellFoundedOn Z E := fun S hS hne => by
    -- first the least Wadge rank, then the least index
    obtain ⟨B₀, hB₀, hmin₀⟩ := exists_least_value (S := S) (fun B => ρ ‘ B)
      (by clear * -; definability) (fun B hB => h.rk.isOrdinal ((hZ' B).1 (hS B hB)).1) hne
    obtain ⟨S', hS'⟩ := separation_exists S (fun B => ρ ‘ B = ρ ‘ B₀) (by clear * -; definability)
    obtain ⟨B, hB, hmin⟩ := exists_least_value (S := S') (odIdx p) (by clear * -; definability)
      (fun B _ => odIdx_ordinal _ _) ⟨B₀, (hS' _).2 ⟨hB₀, rfl⟩⟩
    obtain ⟨hBS, hBρ⟩ := (hS' B).1 hB
    refine ⟨B, hBS, fun B' hB' h' => ?_⟩
    rcases ((hE' _ _).1 h').2 with h₁ | ⟨h₁, h₂⟩
    · exact hmin₀ B' hB' (hBρ ▸ h₁)
    · exact hmin B' ((hS' _).2 ⟨hB', h₁.trans hBρ⟩) h₂
  obtain ⟨f, hf⟩ := exists_rank hwf
  refine ⟨Z, E, f, ?_, hZ', hE', hwf, hf⟩
  refine hK.closed.mem_of_unique (P := IsRankFunction Z E) (by clear * - hZK hEK; kdefinability) hf
    fun f' h' => fun_ext_value h'.1 hf.1 (h'.2.1.trans hf.2.1.symm) fun a ha => ?_
  rw [h'.2.1] at ha
  exact h'.eq hwf hf (subset_refl _) (fun _ _ _ => Iff.rfl) a ha

include h hK hM hAD hDC hp in
/-- The rank of `B` in this order is less than `lam`. -/
lemma rankIdx_lt {Z E f B : M} (hfK : f ∈ K) (hf : IsRankIdx ρ p Z E f) (hB : B ∈ Z) :
    f ‘ B ∈ lam := by
  classical
  obtain ⟨j, hjK, hj⟩ := hK.coding
  obtain ⟨e, heK, he⟩ := hK.enum
  obtain ⟨hBR, hBp⟩ := (hf.mem B).1 hB
  have hBK := hp hBp
  let G : M → M := fun x => if tag j x = 0 then f ‘ (cpre e (nth j x 1) B) else
    f ‘ (cpre e (nth j x 1) (((ω : M) ^ (ω : M)) \ B))
  have hG : KFun₁ K G := by
    have : KDef₂ K fun y x : M => (tag j x = 0 ∧ y = f ‘ (cpre e (nth j x 1) B)) ∨
        (tag j x ≠ 0 ∧ y = f ‘ (cpre e (nth j x 1) (((ω : M) ^ (ω : M)) \ B))) := by
      clear * - hjK heK hBK hfK
      refine .or (.and ?_ ?_) (.and ?_ ?_) <;> kdefinability
    refine this.of_iff fun v => ?_
    simp only [G, eq_ite_iff]; exact Iff.rfl
  obtain ⟨π, hπK, -, -, hπ⟩ := hK.exists_graph hK.reals_mem G hG
  refine h.lt_of_surj hK hM hAD (hf.rank.2.2 B hB).1 hπK fun β hβ => ?_
  -- `β` is the rank of some `B'`, which comes before `B`
  obtain ⟨B', hB', rfl⟩ := hf.rank.exists_eq hf.wf hB hβ
  obtain ⟨hBR', hBp'⟩ := (hf.mem B').1 hB'
  have hle : ρ ‘ B' ⊆ ρ ‘ B := by
    have hlt : RankIdxLT ρ p B' B := by
      rcases h.rankIdx_trichotomy hBR' hBR hBp' hBp with rfl | h' | h'
      · exact absurd hβ (mem_irrefl _)
      · exact h'
      · exact absurd (hf.rank.lt hB' hB ((hf.rel _ _).2 ⟨⟨hB, hB'⟩, h'⟩)) (mem_asymm hβ)
    have := h.rk.isOrdinal hBR
    rcases hlt with h' | ⟨h', -⟩
    exacts [IsOrdinal.toIsTransitive.transitive _ h', h' ▸ subset_refl _]
  have h10 : (1 : M) ≠ 0 := FFL.FirstOrder.SetTheory.one_ne_zero
  rcases h.rk.wle_or' hM hAD hDC hBR' hBR hle with h' | h' <;> obtain ⟨r, hr, h'⟩ :=
      h'.exists_cpre he
  · obtain ⟨x, hx, h₀, h₁, -⟩ := exists_tagged hj zero_mem_ω hr hr
    exact ⟨x, hx, by rw [hπ x hx]; simp only [G, h₀, h₁, ite_true]; rw [← h']⟩
  · obtain ⟨x, hx, h₀, h₁, -⟩ := exists_tagged hj one_mem_ω hr hr
    exact ⟨x, hx, by rw [hπ x hx]; simp only [G, h₀, h₁, h10, ite_false]; rw [← h']⟩

include h hK hM hAD hDC hp in
/-- **The set of all sets of reals in `OD p` has an injection into the cut.** -/
theorem exists_injection_OD : ∃ i : M, ∀ B ⊆ (ω : M) ^ (ω : M), B ∈ OD p → i ‘ B ∈ lam ∧
    ∀ B' ⊆ (ω : M) ^ (ω : M), B' ∈ OD p → i ‘ B = i ‘ B' → B = B' := by
  obtain ⟨Z, E, f, hfK, hf⟩ := h.exists_isRankIdx hK hM hAD hDC hp
  refine ⟨f, fun B hB hBp => ?_⟩
  have hBZ := (hf.mem B).2 ⟨hB, hBp⟩
  refine ⟨h.rankIdx_lt hK hM hAD hDC hp hfK hf hBZ, fun B' hB' hBp' he => ?_⟩
  have hBZ' := (hf.mem B').2 ⟨hB', hBp'⟩
  rcases h.rankIdx_trichotomy hB hB' hBp hBp' with h' | h' | h'
  · exact h'
  · have := hf.rank.lt hBZ' hBZ ((hf.rel _ _).2 ⟨⟨hBZ, hBZ'⟩, h'⟩)
    rw [he] at this; exact absurd this (mem_irrefl _)
  · have := hf.rank.lt hBZ hBZ' ((hf.rel _ _).2 ⟨⟨hBZ', hBZ⟩, h'⟩)
    rw [he] at this; exact absurd this (mem_irrefl _)

end IsCut
end ADPlus
