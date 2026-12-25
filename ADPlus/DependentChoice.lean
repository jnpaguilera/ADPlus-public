import ADPlus.Selection

/-!
# Dependent choice

`DC` is dependent choice for arbitrary sets, in any structure. It is not used in the main statement,
and it is not assumed of the ambient model anywhere. It is proved only in inner models such as
`L(D, ℝ)`.

`DCReal.dc`: in a model of ZF in which every set has a selection function, `DC_ℝ` implies `DC`.
Compare Larson, *Extensions of the Axiom of Determinacy*, Remark 0.6.
-/

universe u

namespace ADPlus

/-- **`DC`**, full dependent choice: every serial relation `E` on a nonempty set `X` has an infinite
chain. This is `DCReal` without the restriction to sets of reals. -/
def DC (M : Type u) [setLang.Structure M] : Prop :=
  ∀ X E : M, (∃ x, x ε X) → (∀ x, x ε X → ∃ y, y ε X ∧ App E x y) →
    ∃ w f, IsOmega w ∧ IsFunc f w X ∧
      ∀ n s x y, n ε w → IsSucc s n → App f n x → App f s y → App E x y

/-- `DC` implies `DC_ℝ`. -/
theorem DC.dcReal {M : Type u} [setLang.Structure M] (h : DC M) : DCReal M :=
  fun _ X E _ _ => h X E

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### From `DC_ℝ` to `DC` -/

/-- The `E`-successors of `x` in `X`. -/
noncomputable def succs (X E x : M) : M := {y ∈ X ; ⟨x, y⟩ₖ ∈ E}

lemma mem_succs_iff {X E x y : M} : y ∈ succs X E x ↔ y ∈ X ∧ ⟨x, y⟩ₖ ∈ E := by
  simp only [succs, mem_sep_iff]

instance succs_definable : ℒₛₑₜ-function₃[M] succs := by
  have : ℒₛₑₜ-relation₄[M] (fun a X E x => ∀ y, y ∈ a ↔ y ∈ X ∧ ⟨x, y⟩ₖ ∈ E) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_succs_iff]
  exact Iff.rfl

/-- One step in the computation of the element reached from `a` by a finite sequence of reals. If
`Q` is the relation "`z` leads to `x`" for sequences of length `n`, this is the relation for length
`n + 1`. The real `z` codes a sequence of length `n + 1` as follows: its part `0` codes the first
`n` terms, and its part `1` is the last term. -/
noncomputable def nextRel (j g X E Q : M) : M :=
  {p ∈ ((ω : M) ^ (ω : M) : M) ×ˢ X ; ∃ z y x, p = ⟨z, y⟩ₖ ∧ ⟨nth j z 0, x⟩ₖ ∈ Q ∧
    Sel g (succs X E x) (nth j z 1) y}

lemma mem_nextRel_iff {j g X E Q z y : M} : ⟨z, y⟩ₖ ∈ nextRel j g X E Q ↔
    (z ∈ (ω : M) ^ (ω : M) ∧ y ∈ X) ∧
      ∃ x, ⟨nth j z 0, x⟩ₖ ∈ Q ∧ Sel g (succs X E x) (nth j z 1) y := by
  simp only [nextRel, mem_sep_iff, kpair_mem_iff]
  refine and_congr_right' ⟨?_, fun ⟨x, h⟩ => ⟨z, y, x, rfl, h⟩⟩
  rintro ⟨z', y', x, h, h'⟩
  obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
  exact ⟨x, h'⟩

/-- For a selection function `g` for `X`, a relation `E` on `X` and `a ∈ X`, there is a sequence `J`
of relations such that `J(n)` relates a code `z` of a sequence of `n` reals to the element of `X` to
which the sequence leads from `a`. -/
lemma exists_histories (j g X E a : M) (ha : a ∈ X) :
    ∃ J : M, (∀ z ∈ (ω : M) ^ (ω : M), ∀ y, ⟨z, y⟩ₖ ∈ J ‘ 0 ↔ y = a) ∧
      ∀ n ∈ (ω : M), J ‘ (succ n) = nextRel j g X E (J ‘ n) := by
  have hdef : ℒₛₑₜ-function₁ (nextRel j g X E) := by
    have : ℒₛₑₜ-relation (fun y Q : M => ∀ p, p ∈ y ↔ p ∈ ((ω : M) ^ (ω : M) : M) ×ˢ X ∧
        ∃ z y x, p = ⟨z, y⟩ₖ ∧ ⟨nth j z 0, x⟩ₖ ∈ Q ∧ Sel g (succs X E x) (nth j z 1) y) := by
      clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), nextRel, mem_sep_iff]
    exact Iff.rfl
  let P : M := ℘ (((ω : M) ^ (ω : M) : M) ×ˢ X)
  obtain ⟨F, hF, hFr⟩ := exists_graph (X := P) (Y := P) (nextRel j g X E) hdef
    fun Q _ => mem_power_iff.2 (by simp [nextRel])
  have hP₀ : ((ω : M) ^ (ω : M) : M) ×ˢ ({a} : M) ∈ P :=
    mem_power_iff.2 (prod_subset_prod_of_subset (subset_refl _) (by simpa using ha))
  obtain ⟨J, hJ, hJ0, hJs⟩ := exists_iterate hF hP₀
  refine ⟨J, fun z hz y => by rw [hJ0]; simp [hz], fun n hn => ?_⟩
  rw [hJs n hn, value_eq hF ((hFr _ _).2 ⟨value_mem hJ hn, rfl⟩)]

/-- **`DC_ℝ` implies dependent choice for every set with a selection function.** -/
theorem DCReal.dc_of_selection (h : DCReal M) {X g : M} (hg : IsSelection g X) (E : M)
    (hne : ∃ x, x ε X) (hserial : ∀ x, x ε X → ∃ y, y ε X ∧ App E x y) :
    ∃ w f, IsOmega w ∧ IsFunc f w X ∧
      ∀ n s x y, n ε w → IsSucc s n → App f n x → App f s y → App E x y := by
  obtain ⟨a, ha⟩ := hne
  simp only [mem_iff_mem, app_iff] at ha hserial
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨J, hJ0, hJs⟩ := exists_histories j g X E a ha
  -- each sequence of reals leads to at most one element
  have hJfun : ∀ n ∈ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M), ∀ y y',
      ⟨z, y⟩ₖ ∈ J ‘ n → ⟨z, y'⟩ₖ ∈ J ‘ n → y = y' := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro z hz y y' hy hy'
      rw [(hJ0 z hz y).1 hy, (hJ0 z hz y').1 hy']
    · intro n hn ih z hz y y' hy hy'
      rw [hJs n hn, mem_nextRel_iff] at hy hy'
      obtain ⟨-, x, hx, hy⟩ := hy
      obtain ⟨-, x', hx', hy'⟩ := hy'
      obtain rfl := ih _ (nth_mem hj hz zero_mem_ω) x x' hx hx'
      exact hg.unique hy hy'
  have hJX : ∀ n ∈ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M), ∀ y, ⟨z, y⟩ₖ ∈ J ‘ n → y ∈ X := by
    intro n hn z hz y hy
    rcases zero_or_succ n hn with rfl | ⟨m, hm, rfl⟩
    · exact (hJ0 z hz y).1 hy ▸ ha
    · rw [hJs m hm, mem_nextRel_iff] at hy; exact hy.1.2
  -- a real `w` codes the length `n` of a sequence (part `1`) and the sequence itself (part `0`)
  let len : M → M := fun w => (nth j w 1) ‘ 0
  have hlen : ℒₛₑₜ-function₁ len := by unfold len; clear * -; definability
  have hlenω : ∀ w ∈ (ω : M) ^ (ω : M), len w ∈ (ω : M) := fun w hw =>
    value_mem (nth_mem hj hw one_mem_ω) zero_mem_ω
  let Leads : M → M → Prop := fun w x => ⟨nth j w 0, x⟩ₖ ∈ J ‘ (len w)
  have hLeads : ℒₛₑₜ-relation Leads := by unfold Leads; clear * - hlen; definability
  have hconst : ∀ n ∈ (ω : M), ∃ c ∈ (ω : M) ^ (ω : M), c ‘ 0 = n := fun n hn => by
    obtain ⟨c, hc, hcr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n)
      (by definability) fun _ _ => hn
    exact ⟨c, hc, value_eq hc ((hcr _ _).2 ⟨zero_mem_ω, rfl⟩)⟩
  have hmake : ∀ z ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M),
      ∃ w ∈ (ω : M) ^ (ω : M), nth j w 0 = z ∧ len w = n := fun z hz n hn => by
    obtain ⟨c, hc, hc0⟩ := hconst n hn
    obtain ⟨w, hw, h₀, h₁, -⟩ := exists_code₃ hj hz hc hc
    exact ⟨w, hw, h₀, by simp only [len]; rw [h₁, hc0]⟩
  -- the set of codes and the relation of one-step extension
  obtain ⟨X', hX'⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun w => ∃ x, Leads w x)
    (by clear * - hLeads; definability)
  obtain ⟨E', hE'⟩ := separation_exists (X' ×ˢ X') (fun p => ∃ w w', p = ⟨w, w'⟩ₖ ∧
    len w' = succ (len w) ∧ nth j (nth j w' 0) 0 = nth j w 0) (by clear * - hlen; definability)
  have hE'' : ∀ w w', ⟨w, w'⟩ₖ ∈ E' ↔ (w ∈ X' ∧ w' ∈ X') ∧ len w' = succ (len w) ∧
      nth j (nth j w' 0) 0 = nth j w 0 := fun w w' => by
    rw [hE', kpair_mem_iff]
    refine and_congr_right' ⟨?_, fun h => ⟨w, w', rfl, h⟩⟩
    rintro ⟨w₁, w₁', h, h'⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact h'
  -- a step of the extension relation is a step of `E`
  have hstep : ∀ w w' x x', ⟨w, w'⟩ₖ ∈ E' → Leads w x → Leads w' x' → ⟨x, x'⟩ₖ ∈ E := by
    intro w w' x x' hww' hx hx'
    obtain ⟨⟨hw, hw'⟩, hl, hh⟩ := (hE'' w w').1 hww'
    have hwR := ((hX' w).1 hw).1
    simp only [Leads] at hx hx'
    rw [hl, hJs _ (hlenω w hwR), mem_nextRel_iff, hh] at hx'
    obtain ⟨-, x₀, hx₀, hx'⟩ := hx'
    obtain rfl := hJfun _ (hlenω w hwR) _ (nth_mem hj hwR zero_mem_ω) _ _ hx hx₀
    exact (mem_succs_iff.1 (hg.mem hx')).2
  -- the extension relation is serial
  have hserial' : ∀ w, w ε X' → ∃ w', w' ε X' ∧ App E' w w' := by
    intro w hw
    obtain ⟨hwR, x, hx⟩ := (hX' w).1 hw
    have hn := hlenω w hwR
    have hz := nth_mem hj hwR zero_mem_ω
    have hxX := hJX _ hn _ hz x hx
    obtain ⟨y, hyX, hxy⟩ := hserial x hxX
    obtain ⟨r, y', hy'⟩ := hg.total (Y := succs X E x) (fun u hu => (mem_succs_iff.1 hu).1)
      ⟨y, mem_succs_iff.2 ⟨hyX, hxy⟩⟩
    obtain ⟨z', hz', h₀, h₁, -⟩ := exists_code₃ hj hz (hg.real hy') (hg.real hy')
    obtain ⟨w', hw', hw₀, hw₁⟩ := hmake z' hz' (succ (len w)) (ω_succ_closed hn)
    have hlead : Leads w' y' := by
      simp only [Leads]
      rw [hw₀, hw₁, hJs _ hn, mem_nextRel_iff, h₀, h₁]
      exact ⟨⟨hz', (mem_succs_iff.1 (hg.mem hy')).1⟩, x, hx, hy'⟩
    have hw'X : w' ∈ X' := (hX' w').2 ⟨hw', y', hlead⟩
    exact ⟨w', hw'X, app_iff.2 ((hE'' w w').2 ⟨⟨hw, hw'X⟩, hw₁, by rw [hw₀, h₀]⟩)⟩
  have hne : ∃ w, w ε X' := by
    obtain ⟨w, hw, h₀, h₁⟩ := hmake (identity ω) (identity_mem_function ω) 0 zero_mem_ω
    refine ⟨w, (hX' w).2 ⟨hw, a, ?_⟩⟩
    simp only [Leads]
    rw [h₁, hJ0 _ (h₀ ▸ identity_mem_function ω)]
  -- `DC_ℝ` gives an infinite sequence of codes, and hence an infinite `E`-chain
  obtain ⟨_, f, hω, hf, hchain⟩ := h _ X' E' (isReals_iff.2 rfl)
    (fun w hw => ((hX' w).1 hw).1) hne hserial'
  obtain rfl := isOmega_iff.1 hω
  have hf' := isFunc_iff.1 hf
  have hfX : ∀ n ∈ (ω : M), f ‘ n ∈ X' := fun n hn => value_mem hf' hn
  obtain ⟨c, hc⟩ := separation_exists ((ω : M) ×ˢ X)
    (fun p => ∃ n x, p = ⟨n, x⟩ₖ ∧ Leads (f ‘ n) x) (by clear * - hLeads; definability)
  have hc' : ∀ n x, ⟨n, x⟩ₖ ∈ c ↔ (n ∈ (ω : M) ∧ x ∈ X) ∧ Leads (f ‘ n) x := fun n x => by
    rw [hc, kpair_mem_iff]
    refine and_congr_right' ⟨?_, fun h => ⟨n, x, rfl, h⟩⟩
    rintro ⟨n', x', h, h'⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact h'
  refine ⟨ω, c, isOmega_iff.2 rfl, isFunc_iff.2 (mem_function.intro (fun p hp => ((hc p).1 hp).1)
    fun n hn => ?_), fun n s x y hn hs hx hy => ?_⟩
  · obtain ⟨hwR, x, hx⟩ := (hX' _).1 (hfX n hn)
    have hz := nth_mem hj hwR zero_mem_ω
    exact ⟨x, (hc' _ _).2 ⟨⟨hn, hJX _ (hlenω _ hwR) _ hz x hx⟩, hx⟩, fun x' hx' =>
      hJfun _ (hlenω _ hwR) _ hz _ _ ((hc' _ _).1 hx').2 hx⟩
  · obtain rfl := isSucc_iff.1 hs
    rw [app_iff] at hx hy ⊢
    have := hchain n (succ n) (f ‘ n) (f ‘ (succ n)) hn hs
      (app_iff.2 (kpair_value_mem hf' hn)) (app_iff.2 (kpair_value_mem hf' (ω_succ_closed hn)))
    exact hstep _ _ x y (app_iff.1 this) ((hc' _ _).1 hx).2 ((hc' _ _).1 hy).2

/-- **`DC_ℝ` implies `DC` if every set has a selection function.** For `V = L(D, ℝ)` this is the
main part of the proof of the manuscript's Lemma `loc`(1). -/
theorem DCReal.dc (h : DCReal M) (hsel : ∀ X : M, ∃ g : M, IsSelection g X) : DC M :=
  fun X E hne hserial =>
    let ⟨_, hg⟩ := hsel X
    h.dc_of_selection hg E hne hserial

/-- `DC_ℝ` implies dependent choice for every set `X` that is an image of the set of reals. -/
theorem DCReal.chain (h : DCReal M) {X : M} (hX : IsRealImage X) (E : M) (hne : ∃ x, x ∈ X)
    (hserial : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ E) :
    ∃ f ∈ X ^ (ω : M), ∀ n ∈ (ω : M), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ E := by
  obtain ⟨g, hg⟩ := exists_selection hX fun _ hx => InL.of_mem_base hx
  obtain ⟨_, f, hω, hf, hchain⟩ := h.dc_of_selection hg E hne fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hserial x hx
    exact ⟨y, hy, app_iff.2 hxy⟩
  obtain rfl := isOmega_iff.1 hω
  have hf' := isFunc_iff.1 hf
  exact ⟨f, hf', fun n hn => app_iff.1 (hchain n _ _ _ hn (isSucc_iff.2 rfl)
    (app_iff.2 (kpair_value_mem hf' hn)) (app_iff.2 (kpair_value_mem hf' (ω_succ_closed hn))))⟩

end ADPlus
