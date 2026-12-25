import ADPlus.ExactPositions
import ADPlus.DefinableSubsets

/-!
# The rank bound (Theorem `bound`)

Let `K = RealOD q` be a cut class with cut `lam`, and `Rel` a relation on the reals of the form
`y Rel x ⇔ ∃ z ∀ n ⟨⟨y, x⟩, z⟩ ∈ H_n` with `H_n ∈ K` for all `n ∈ ω`. If `Rel` has a rank function,
the set of its values has an injection into `lam` (`ADReal.rank_bound`). The sequence of the sets
`H_n` need not belong to `K`.

*Proof.* Choose a real `r` such that all `H_n` are generated in `OD q'`, `q' = ⟨q, r⟩`. For every
rank `α` there are `m ∈ ω` and a set `D ∈ OD q'` of reals such that `α` is the largest rank of the
last point of a chain of length `m` coded in `D`: for almost all countable `s` there is such a set
in `OD ⟨q', s⟩` (`exists_exactAt`), and these sets are glued along the normal measure. So `α` is
determined by `m` and `D`, and the sets of reals in `OD q'` inject into `lam`. -/

universe u
namespace ADPlus
open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation
variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Gluing of sets chosen in `OD ⟨q, s⟩` -/

/-- `C` is the member of `OD ⟨q, s⟩` of least index such that `C ⊆ s` and `R s C`. -/
def LeastIn (R : M → M → Prop) (q s C : M) : Prop := (C ∈ OD ⟨q, s⟩ₖ ∧ C ⊆ s ∧ R s C) ∧
  ∀ C' ⊆ s, C' ∈ OD ⟨q, s⟩ₖ → R s C' → odIdx ⟨q, s⟩ₖ C' ∉ odIdx ⟨q, s⟩ₖ C

lemma leastIn_definable {R : M → M → Prop} (hR : ℒₛₑₜ-relation R) (q : M) :
    ℒₛₑₜ-relation (LeastIn R q) := by unfold LeastIn; definability

lemma LeastIn.unique {R : M → M → Prop} {q s C C' : M} (h : LeastIn R q s C)
    (h' : LeastIn R q s C') : C = C' := by
  have := odIdx_ordinal (⟨q, s⟩ₖ : M) C
  have := odIdx_ordinal (⟨q, s⟩ₖ : M) C'
  refine odIdx_inj h.1.1 h'.1.1 ?_
  rcases IsOrdinal.mem_trichotomy (α := odIdx ⟨q, s⟩ₖ C) (β := odIdx ⟨q, s⟩ₖ C') with h₁ | h₁ | h₁
  exacts [absurd h₁ (h'.2 C h.1.2.1 h.1.1 h.1.2.2), h₁, absurd h₁ (h.2 C' h'.1.2.1 h'.1.1 h'.1.2.2)]

/-- **Gluing.** If for almost all `s` some `C ⊆ s` in `OD ⟨q, s⟩` satisfies `R s C`, there is one
set `D ∈ OD q` of reals such that `R s (D ∩ s)` for almost all `s`. -/
theorem IsDegSys.exists_glued {j c F : M} (h : IsDegSys j c F) (hM : M ⊨ ZF) (hR : ADReal M) {q : M}
    (hj : j ∈ OD q) (hF : F ∈ OD q) (R : M → M → Prop) (hRd : ℒₛₑₜ-relation R)
    (hex : Alm j F fun s => ∃ C ∈ OD (⟨q, s⟩ₖ : M), C ⊆ s ∧ R s C) :
    ∃ D ∈ OD q, D ⊆ (ω : M) ^ (ω : M) ∧ Alm j F fun s => R s (D ∩ s) := by
  have hd := leastIn_definable hRd q
  have h₁ : Alm j F fun s => ∃ C, LeastIn R q s C := hex.mono fun s _ ⟨C, hC, hCs, hRC⟩ => by
    obtain ⟨S, hS⟩ := separation_exists (℘ s) (fun C => C ∈ OD ⟨q, s⟩ₖ ∧ R s C)
      (by clear * - hRd; definability)
    obtain ⟨C, hC, hmin⟩ := exists_least_value (S := S) (odIdx ⟨q, s⟩ₖ) (by clear * -; definability)
      (fun C _ => odIdx_ordinal _ _) ⟨C, (hS C).2 ⟨mem_power_iff.2 hCs, hC, hRC⟩⟩
    obtain ⟨hCs, hCp, hRC⟩ := (hS C).1 hC
    exact ⟨C, ⟨hCp, mem_power_iff.1 hCs, hRC⟩, fun C' h₁ h₂ h₃ =>
      hmin C' ((hS C').2 ⟨mem_power_iff.2 h₁, h₂, h₃⟩)⟩
  have hQ : ℒₛₑₜ-relation (fun s w => ∃ C, LeastIn R q s C ∧ w ∈ C) := by
    clear * - hd; definability
  have hlim := h.alm_limit hM hR _ hQ
  obtain ⟨D, hD⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun w => Alm j F fun s => ∃ C, LeastIn R q s C ∧ w ∈ C) (Alm.definable hQ)
  have hDs : D ⊆ (ω : M) ^ (ω : M) := fun w hw => ((hD w).1 hw).1
  have htr : Alm j F fun s => LeastIn R q s (D ∩ s) :=
    (h.alm_and h₁ hlim).mono fun s hs ⟨⟨C, hC⟩, hl⟩ => by
      have : D ∩ s = C := by
        ext w
        rw [mem_inter_iff, hD]
        constructor
        · rintro ⟨⟨-, hw⟩, hws⟩
          obtain ⟨C', hC', hwC⟩ := (hl w hws).1 hw
          rwa [← hC'.unique hC]
        · intro hw
          have hws := hC.1.2.1 w hw
          exact ⟨⟨hs.sub w hws, (hl w hws).2 ⟨C, hC, hw⟩⟩, hws⟩
      rwa [this]
  exact ⟨D, h.mem_OD_of_alm hM hR hj hF hDs (htr.mono fun s _ h' => h'.1.1), hDs,
    htr.mono fun s _ h' => h'.1.2.2⟩

/-! ### Closure properties of almost all countable sets -/

/-- `w'` codes the same links as `w` below `m`, and the link `a` at `m`. -/
def Replaces (j m w a w' : M) : Prop := (∀ k ∈ m, nth j w' k = nth j w k) ∧ nth j w' m = a

lemma replaces_definable (j : M) : ℒₛₑₜ-relation₄ (Replaces j) := by unfold Replaces; definability

lemma exists_replaces {j m w a : M} (hj : IsCoding j) (hw : w ∈ (ω : M) ^ (ω : M))
    (ha : a ∈ (ω : M) ^ (ω : M)) (hm : m ∈ (ω : M)) :
    ∃ w' ∈ (ω : M) ^ (ω : M), Replaces j m w a w' := by
  classical
  obtain ⟨g, hg, hgr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun k => if k = m then a else nth j w k) (by
      change ℒₛₑₜ-relation (fun y k : M => y = if k = m then a else nth j w k)
      simp only [eq_ite_iff]; clear * -; definability) fun k hk => by
      split_ifs; exacts [ha, nth_mem hj hw hk]
  obtain ⟨w', hw', hv⟩ := exists_code hj hg
  refine ⟨w', hw', fun k hk => ?_, ?_⟩
  · have hkω := subset_omega_of_mem m hm k hk
    rw [hv k hkω, value_eq hg ((hgr _ _).2 ⟨hkω, rfl⟩)]
    exact ite_eq_right fun he : k = m => mem_irrefl m (he ▸ hk)
  · rw [hv m hm, value_eq hg ((hgr _ _).2 ⟨hm, rfl⟩)]; simp

/-- Almost all countable closed sets are closed under the replacement of one link. -/
lemma alm_replaces {j c F : M} (h : IsDegSys j c F) (hM : M ⊨ ZF) (hR : ADReal M) :
    Alm j F fun s => ∀ w ∈ s, ∀ a ∈ s, ∀ m ∈ (ω : M), ∃ w' ∈ s, Replaces j m w a w' := by
  have hd := replaces_definable j
  refine hR.alm_normal hM h (fun s w => ∀ a ∈ s, ∀ m ∈ (ω : M), ∃ w' ∈ s, Replaces j m w a w')
    (by clear * - hd; definability) fun w hw => ?_
  refine hR.alm_normal hM h (fun s a => ∀ m ∈ (ω : M), ∃ w' ∈ s, Replaces j m w a w')
    (by clear * - hd; definability) fun a ha => ?_
  refine h.alm_nat hM hR (fun s m => ∃ w' ∈ s, Replaces j m w a w')
    (by clear * - hd; definability) fun m hm => ?_
  obtain ⟨w', hw', h'⟩ := exists_replaces h.coding hw ha hm
  exact (IsDegSys.alm_mem hw').mono fun s _ hs => ⟨w', hs, h'⟩

/-- Almost all countable closed sets have the closure properties used in `exists_exactAt`. -/
theorem alm_linkClosed {j c F Hs rk α a₀ : M} (h : IsDegSys j c F) (hM : M ⊨ ZF)
    (hR : ADReal M) (ha₀ : a₀ ∈ (ω : M) ^ (ω : M)) (ha₀α : α ⊆ rk ‘ (bt j a₀))
    (hdown : ∀ x ∈ (ω : M) ^ (ω : M), α ∈ rk ‘ x → ∃ a ∈ (ω : M) ^ (ω : M),
      (∀ n ∈ (ω : M), a ∈ Hs ‘ n) ∧ tp j a = x ∧ α ⊆ rk ‘ (bt j a)) :
    Alm j F fun s => LinkClosed j Hs rk s α := by
  -- a point below
  have h₂ : Alm j F fun s => ∀ a ∈ s, α ∈ rk ‘ (bt j a) → ∃ a' ∈ s, (∀ n ∈ (ω : M), a' ∈ Hs ‘ n) ∧
      tp j a' = bt j a ∧ α ⊆ rk ‘ (bt j a') := by
    refine hR.alm_normal hM h (fun s a => α ∈ rk ‘ (bt j a) → ∃ a' ∈ s,
      (∀ n ∈ (ω : M), a' ∈ Hs ‘ n) ∧ tp j a' = bt j a ∧ α ⊆ rk ‘ (bt j a'))
      (by clear * -; definability) fun a ha => ?_
    by_cases hα : α ∈ rk ‘ (bt j a)
    · obtain ⟨a', ha', h'⟩ := hdown _ (bt_mem h.coding ha) hα
      exact (IsDegSys.alm_mem ha').mono fun s _ hs _ => ⟨a', hs, h'⟩
    · exact (IsDegSys.alm_mem ha).mono fun s _ _ h' => absurd h' hα
  exact (h.alm_and (alm_replaces h hM hR) (h.alm_and h₂ (IsDegSys.alm_mem ha₀))).mono fun s _ ⟨h₃,
      h₄, h₅⟩ =>
    ⟨h₃, h₄, a₀, h₅, ha₀α⟩

/-- **Global exact positions.** Every rank `α` is the largest rank of the last point of a chain of
length `m` coded in `D`, for some `m ∈ ω` and some set `D ∈ OD q` of reals. -/
theorem exists_exact_OD {j c F q Hs rk α : M} (h : IsDegSys j c F) (hM : M ⊨ ZF)
    (hR : ADReal M) (hj : j ∈ OD q) (hF : F ∈ OD q)
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ∈ IB q ((ω : M) ^ (ω : M)))
    (hrk : ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (rk ‘ x))
    (hlink : ∀ a ∈ (ω : M) ^ (ω : M), (∀ n ∈ (ω : M), a ∈ Hs ‘ n) →
      rk ‘ (bt j a) ∈ rk ‘ (tp j a))
    (hdown : ∀ x ∈ (ω : M) ^ (ω : M), α ∈ rk ‘ x → ∃ a ∈ (ω : M) ^ (ω : M),
      (∀ n ∈ (ω : M), a ∈ Hs ‘ n) ∧ tp j a = x ∧ α ⊆ rk ‘ (bt j a))
    (hα : ∃ x ∈ (ω : M) ^ (ω : M), rk ‘ x = α) :
    ∃ m ∈ (ω : M), ∃ D ∈ OD q, D ⊆ (ω : M) ^ (ω : M) ∧ ExactAt j Hs rk m D α := by
  obtain ⟨x, hx, rfl⟩ := hα
  -- a link with lower point `x`
  have ha₁ := rpair_mem h.coding hx hx
  have ha₀ := rpair_mem h.coding ha₁ ha₁
  have hbt : bt j (rpair j (rpair j x x) (rpair j x x)) = x := by
    rw [bt, nth_rpair₀ h.coding ha₁ ha₁, nth_rpair₀ h.coding hx hx]
  have hcl := alm_linkClosed (Hs := Hs) (rk := rk) h hM hR ha₀ (hbt.symm ▸ subset_refl _) hdown
  generalize hα : rk ‘ x = α at hcl hdown ⊢
  have hαo : IsOrdinal α := hα ▸ hrk x hx
  have hEd : ℒₛₑₜ-relation (fun m C : M => ExactAt j Hs rk m C α) := by
    unfold ExactAt; clear * -; definability
  obtain ⟨m, hm, h₁⟩ := h.alm_exists_nat hM hR
    (fun s m => ∃ C ∈ OD (⟨q, s⟩ₖ : M), C ⊆ s ∧ ExactAt j Hs rk m C α)
    (by clear * - hEd; definability) (hcl.mono fun s hs hc => by
      obtain ⟨hq, hsp⟩ := of_kpair_OD (self_mem_OD (⟨q, s⟩ₖ : M))
      exact exists_exactAt h hs hsp (OD.subset_of_mem hq hj) hM (hR.ad hM) (hR.dcReal hM) hq hHs hrk
        hlink hαo hc)
  obtain ⟨D, hD, hDs, h₂⟩ := h.exists_glued hM hR hj hF (fun _ C => ExactAt j Hs rk m C α)
    (by clear * - hEd; definability) h₁
  refine ⟨m, hm, D, hD, hDs, ?_, fun w hw hwV hwα => ?_⟩
  · by_contra hno
    refine h.alm_false (h₂.mono fun s _ ⟨⟨w, hw, h'⟩, _⟩ => hno ⟨w, (mem_inter_iff.1 hw).1, h'⟩)
  · exact h.alm_false ((h.alm_and h₂ (IsDegSys.alm_mem (hDs w hw))).mono fun s _ ⟨h₃, h₄⟩ =>
      h₃.2 w (mem_inter_iff.2 ⟨hw, h₄⟩) hwV hwα)

/-- The rank is determined by the exact position. -/
lemma ExactAt.unique {j Hs rk m C α β : M} (hrk : ∀ x, x ∈ (ω : M) ^ (ω : M) → IsOrdinal (rk ‘ x))
    (hj : IsCoding j) (hm : m ∈ (ω : M)) (hC : C ⊆ (ω : M) ^ (ω : M)) (h : ExactAt j Hs rk m C α)
    (h' : ExactAt j Hs rk m C β) : α = β := by
  obtain ⟨⟨w, hw, hwV, rfl⟩, h₁⟩ := h
  obtain ⟨⟨w', hw', hwV', rfl⟩, h₂⟩ := h'
  have := hrk _ (bt_mem hj (nth_mem hj (hC w hw) hm))
  have := hrk _ (bt_mem hj (nth_mem hj (hC w' hw') hm))
  rcases IsOrdinal.mem_trichotomy (α := rk ‘ (bt j (nth j w m))) (β := rk ‘ (bt j (nth j w' m)))
    with h₃ | h₃ | h₃
  exacts [absurd h₃ (h₁ w' hw' hwV'), h₃, absurd h₃ (h₂ w hw hwV)]

/-! ### Injections -/

/-- If the elements of `X` have codes in a class that injects into an ordinal, and distinct elements
have distinct codes, then `X` injects into this ordinal. -/
lemma exists_injection_of_codes {X lam i₀ : M} (hlam : IsOrdinal lam) (Q : M → M → Prop)
    (hQ : ℒₛₑₜ-relation Q) (hex : ∀ α ∈ X, ∃ B, Q α B) (hlt : ∀ α ∈ X, ∀ B, Q α B → i₀ ‘ B ∈ lam)
    (hinj : ∀ α ∈ X, ∀ β ∈ X, ∀ B B', Q α B → Q β B' → i₀ ‘ B = i₀ ‘ B' → α = β) :
    ∃ i : M, ∀ α ∈ X, i ‘ α ∈ lam ∧ ∀ β ∈ X, i ‘ α = i ‘ β → α = β := by
  obtain ⟨i, hi⟩ := separation_exists (X ×ˢ lam) (fun z => (∃ B, Q (kpair.π₁ z) B ∧
    i₀ ‘ B = kpair.π₂ z) ∧ ∀ B, Q (kpair.π₁ z) B → i₀ ‘ B ∉ kpair.π₂ z)
    (by clear * - hQ; definability)
  have hi' : ∀ α ξ, ⟨α, ξ⟩ₖ ∈ i ↔ (α ∈ X ∧ ξ ∈ lam) ∧ (∃ B, Q α B ∧ i₀ ‘ B = ξ) ∧
      ∀ B, Q α B → i₀ ‘ B ∉ ξ := fun α ξ => by
    rw [hi, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hv : ∀ α ∈ X, i ‘ α ∈ lam ∧ ∃ B, Q α B ∧ i₀ ‘ B = i ‘ α := fun α hα => by
    obtain ⟨B₀, hB₀⟩ := hex α hα
    obtain ⟨ξ, ⟨-, ⟨B, hB, rfl⟩, hmin⟩, -⟩ :=
        exists_least_ordinal (fun ξ => ∃ B, Q α B ∧ i₀ ‘ B = ξ)
      (by clear * - hQ; definability) ⟨_, .of_mem (hlt α hα B₀ hB₀), B₀, hB₀, rfl⟩
    have hBl := hlt α hα B hB
    have he : i ‘ α = i₀ ‘ B := by
      refine value_eq_of_unique ((hi' _ _).2 ⟨⟨hα, hBl⟩, ⟨B, hB, rfl⟩, fun B' hB' h' =>
        hmin _ h' ⟨B', hB', rfl⟩⟩) fun ξ hξ => ?_
      obtain ⟨-, ⟨B', hB', rfl⟩, h'⟩ := (hi' _ _).1 hξ
      have : IsOrdinal (i₀ ‘ B') := .of_mem (hlt α hα B' hB')
      have : IsOrdinal (i₀ ‘ B) := .of_mem hBl
      rcases IsOrdinal.mem_trichotomy (α := i₀ ‘ B') (β := i₀ ‘ B) with h₁ | h₁ | h₁
      exacts [absurd ⟨B', hB', rfl⟩ (hmin _ h₁), h₁, absurd h₁ (h' B hB)]
    exact ⟨he ▸ hBl, B, hB, he.symm⟩
  refine ⟨i, fun α hα => ⟨(hv α hα).1, fun β hβ he => ?_⟩⟩
  obtain ⟨B, hB, h₁⟩ := (hv α hα).2
  obtain ⟨B', hB', h₂⟩ := (hv β hβ).2
  exact hinj α hα β hβ B B' hB hB' (by rw [h₁, h₂, he])

/-- `B` codes a pair `(m, D)` that is exact for `α`. -/
def CodesExact (j Hs rk α B : M) : Prop := ∃ m ∈ (ω : M), ∃ D, D ⊆ (ω : M) ^ (ω : M) ∧
  (∀ w, w ∈ B ↔ w ∈ (ω : M) ^ (ω : M) ∧ tag j w = m ∧ nth j w 1 ∈ D) ∧ ExactAt j Hs rk m D α

lemma codesExact_definable (j Hs rk : M) : ℒₛₑₜ-relation (CodesExact j Hs rk) := by
  unfold CodesExact ExactAt; definability

lemma CodesExact.unique {j Hs rk α β B : M} (hrk : ∀ x, x ∈ (ω : M) ^ (ω : M) → IsOrdinal (rk ‘ x))
    (hj : IsCoding j) (h : CodesExact j Hs rk α B) (h' : CodesExact j Hs rk β B) : α = β := by
  obtain ⟨m, hm, D, hD, hB, hex⟩ := h
  obtain ⟨m', hm', D', hD', hB', hex'⟩ := h'
  have key : ∀ {m m' D D' : M}, m ∈ (ω : M) → D ⊆ (ω : M) ^ (ω : M) →
      (∀ w, w ∈ B ↔ w ∈ (ω : M) ^ (ω : M) ∧ tag j w = m ∧ nth j w 1 ∈ D) →
      (∀ w, w ∈ B ↔ w ∈ (ω : M) ^ (ω : M) ∧ tag j w = m' ∧ nth j w 1 ∈ D') →
      ∀ v ∈ D, m = m' ∧ v ∈ D' := fun {m m' D D'} hm hD hB hB' v hv => by
    obtain ⟨w, hw, h₀, h₁, -⟩ := exists_tagged hj hm (hD v hv) (hD v hv)
    obtain ⟨-, h₂, h₃⟩ := (hB' w).1 ((hB w).2 ⟨hw, h₀, h₁ ▸ hv⟩)
    exact ⟨h₀ ▸ h₂, h₁ ▸ h₃⟩
  obtain ⟨w, hw, -⟩ := hex.1
  obtain ⟨rfl, -⟩ := key hm hD hB hB' w hw
  obtain rfl : D = D' := by
    ext v; exact ⟨fun hv => (key hm hD hB hB' v hv).2, fun hv => (key hm hD' hB' hB v hv).2⟩
  exact hex.unique hrk hj hm hD hex'

/-! ### The parameter -/

/-- `IB` is monotone in the parameter. -/
lemma IB.mono {q p X : M} (hq : q ∈ OD p) (hX : X ∈ OD q) (hXR : X ⊆ (ω : M) ^ (ω : M)) :
    ∀ C ∈ IB q X, C ∈ IB p X := by
  have hXp := OD.subset_of_mem hq hX
  exact IB.induction hX hXR (by clear * -; definability) (fun n hn m hm => IB.basic hXp hn hm)
    (fun C _ h => IB.compl hXp h) fun E hE h => IB.sUnion hXp (OD.subset_of_mem hq hE)
      fun C hC => (h C hC).2

/-- Countably many sets of reals in `RealOD q` are generated in `OD ⟨q, r⟩` for one real `r`. -/
theorem ADReal.exists_real_seq_mem_IB (hM : M ⊨ ZF) (hR : ADReal M) {j q Hs : M}
    (hj : IsCoding j) (hjq : j ∈ OD q) (hK : IsCutClass (RealOD q))
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Hs ‘ n ∈ RealOD q) :
    ∃ r ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), Hs ‘ n ∈ IB ⟨q, r⟩ₖ ((ω : M) ^ (ω : M)) := by
  obtain ⟨f, hf, hfs⟩ := (hR.dcReal hM).exists_seq
    (fun n r => r ∈ (ω : M) ^ (ω : M) ∧ Hs ‘ n ∈ IB ⟨q, r⟩ₖ ((ω : M) ^ (ω : M)))
    (by clear * -; definability) (fun n hn => hR.exists_real_mem_IB hM hK (hHs n hn).1 (hHs n hn).2)
    fun _ _ h => h.1
  obtain ⟨r, hr, hrf⟩ := exists_code hj hf
  refine ⟨r, hr, fun n hn => IB.mono ?_ (reals_mem_OD _) (subset_refl _) _ (hfs n hn).2⟩
  -- `f ‘ n` is definable from `r`
  have hOD := OD.isDefClosed (⟨q, r⟩ₖ : M)
  obtain ⟨hq, hrO⟩ := of_kpair_OD (self_mem_OD (⟨q, r⟩ₖ : M))
  rw [← hrf n hn]
  exact hOD.kpair_mem hq (hOD.fun_mem (f := fun v => nth (v 0) (v 1) (v 2)) (v := ![j, r, n])
    (by kdefinability) (by
      simp [Fin.forall_fin_succ, OD.subset_of_mem hq hjq, hrO, ordinal_mem_OD _ (.nat hn)]))

/-! ### Links and the relation -/

/-- The real `⟨⟨y, x⟩, z⟩` for a link `a` with lower point `y`, upper point `x` and witness `z`. -/
noncomputable def linkTriple (j a : M) : M := rpair j (rpair j (bt j a) (tp j a)) (nth j a 1)

instance linkTriple_kdefinable {K : Set M} : KFun₂ K (linkTriple : M → M → M) := by
  unfold linkTriple; kdefinability
instance linkTriple_definable : ℒₛₑₜ-function₂[M] linkTriple :=
  KDef.definable (K := (∅ : Set M)) inferInstance

lemma linkTriple_cont {j : M} (hj : IsCoding j) : ContFn (linkTriple j) := by
  have h₀ := ContFn.nth hj (zero_mem_ω (V := M))
  have h₁ := ContFn.nth hj (one_mem_ω (V := M))
  have hd : ℒₛₑₜ-function₁ (fun a : M => nth j a 0) := by clear * -; definability
  exact ((h₀.comp h₀ hd).rpair hj (h₁.comp h₀ hd)).rpair hj h₁

/-- The link with given components. -/
lemma link_spec {j x y z : M} (hj : IsCoding j) (hy : y ∈ (ω : M) ^ (ω : M))
    (hx : x ∈ (ω : M) ^ (ω : M)) (hz : z ∈ (ω : M) ^ (ω : M)) :
    bt j (rpair j (rpair j y x) z) = y ∧ tp j (rpair j (rpair j y x) z) = x ∧
      linkTriple j (rpair j (rpair j y x) z) = rpair j (rpair j y x) z := by
  have hp := rpair_mem hj hy hx
  have h₁ : bt j (rpair j (rpair j y x) z) = y := by
    rw [bt, nth_rpair₀ hj hp hz, nth_rpair₀ hj hy hx]
  have h₂ : tp j (rpair j (rpair j y x) z) = x := by
    rw [tp, nth_rpair₀ hj hp hz, nth_rpair₁ hj hy hx]
  exact ⟨h₁, h₂, by rw [linkTriple, h₁, h₂, nth_rpair₁ hj hp hz]⟩

/-- The sets of all links whose triple is in `H_n`. -/
lemma exists_linkSets {j p Hs : M} (hj : IsCoding j) (hjp : j ∈ OD p)
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ∈ IB p ((ω : M) ^ (ω : M))) :
    ∃ Ls : M, (∀ n ∈ (ω : M), ∀ a, a ∈ Ls ‘ n ↔ a ∈ (ω : M) ^ (ω : M) ∧ linkTriple j a ∈ Hs ‘ n) ∧
      ∀ n ∈ (ω : M), Ls ‘ n ∈ IB p ((ω : M) ^ (ω : M)) := by
  obtain ⟨Ls, hLs⟩ := exists_graph' (ω : M) (fun n => {a ∈ (ω : M) ^ (ω : M) ;
      linkTriple j a ∈ Hs ‘ n}) (by
    have : ℒₛₑₜ-relation (fun y n : M => ∀ a, a ∈ y ↔ a ∈ (ω : M) ^ (ω : M) ∧
        linkTriple j a ∈ Hs ‘ n) := by clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), mem_sep_iff]; exact Iff.rfl)
  have hLs' : ∀ n ∈ (ω : M), ∀ a, a ∈ Ls ‘ n ↔ a ∈ (ω : M) ^ (ω : M) ∧ linkTriple j a ∈ Hs ‘ n :=
    fun n hn a => by rw [hLs n hn, mem_sep_iff]
  exact ⟨Ls, hLs', fun n hn => IB.preimage (linkTriple_cont hj) (by kdefinability) _ (hHs n hn) _
    (hLs' n hn)⟩

/-! ### The theorem -/

/-- **The rank bound.** Let `RealOD q` be a cut class with cut `lam`, and let `Rel` be the relation
on the reals given by `y Rel x ⇔ ∃ z ∀ n ⟨⟨y, x⟩, z⟩ ∈ H_n`, with all `H_n` in `RealOD q`. If `rk`
is a rank function of `Rel`, the set of its values has an injection into `lam`. -/
theorem ADReal.rank_bound (hM : M ⊨ ZF) (hR : ADReal M) {j c F q ρ lam Hs Rel rk : M}
    (h : IsDegSys j c F) (hj : j ∈ OD q) (hF : F ∈ OD q) (hK : IsCutClass (RealOD q))
    (hcut : IsCut (RealOD q) ρ lam)
    (hHs : ∀ n ∈ (ω : M), Hs ‘ n ⊆ (ω : M) ^ (ω : M) ∧ Hs ‘ n ∈ RealOD q)
    (hRel : ∀ y x, ⟨y, x⟩ₖ ∈ Rel ↔ (y ∈ (ω : M) ^ (ω : M) ∧ x ∈ (ω : M) ^ (ω : M)) ∧
      ∃ z ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), rpair j (rpair j y x) z ∈ Hs ‘ n)
    (hrk : IsRankFunction ((ω : M) ^ (ω : M)) Rel rk) :
    ∃ i : M, ∀ α ∈ range rk, i ‘ α ∈ lam ∧ ∀ β ∈ range rk, i ‘ α = i ‘ β → α = β := by
  have hjc := h.coding
  obtain ⟨r, hr, hHr⟩ := hR.exists_real_seq_mem_IB hM hjc hj hK hHs
  have hp : OD (⟨q, r⟩ₖ : M) ⊆ RealOD q := fun x hx => ⟨r, hr, hx⟩
  obtain ⟨hqp, -⟩ := of_kpair_OD (self_mem_OD (⟨q, r⟩ₖ : M))
  generalize (⟨q, r⟩ₖ : M) = p at hHr hp hqp
  have hjp := OD.subset_of_mem hqp hj
  have hFp := OD.subset_of_mem hqp hF
  obtain ⟨Ls, hLs, hLsI⟩ := exists_linkSets hjc hjp hHr
  have ho : ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (rk ‘ x) := fun x hx => (hrk.2.2 x hx).1
  have hval : ∀ α ∈ range rk, ∃ x ∈ (ω : M) ^ (ω : M), rk ‘ x = α := fun α hα => by
    have hf : rk ∈ range rk ^ ((ω : M) ^ (ω : M)) := hrk.2.1 ▸ hrk.1.mem_function
    obtain ⟨x, hx⟩ := mem_range_iff.1 hα
    exact ⟨x, (mem_of_mem_functions hf hx).1, value_eq hf hx⟩
  -- a link decreases the rank
  have hlink : ∀ a ∈ (ω : M) ^ (ω : M), (∀ n ∈ (ω : M), a ∈ Ls ‘ n) →
      rk ‘ (bt j a) ∈ rk ‘ (tp j a) := fun a ha haL => by
    have h₁ := bt_mem hjc ha
    have h₂ := tp_mem hjc ha
    exact hrk.lt h₂ h₁ ((hRel _ _).2 ⟨⟨h₁, h₂⟩, nth j a 1, nth_mem hjc ha one_mem_ω,
      fun n hn => ((hLs n hn a).1 (haL n hn)).2⟩)
  -- below a point of rank greater than `α` there is a point of rank at least `α`
  have hdown : ∀ α, ∀ x ∈ (ω : M) ^ (ω : M), α ∈ rk ‘ x → ∃ a ∈ (ω : M) ^ (ω : M),
      (∀ n ∈ (ω : M), a ∈ Ls ‘ n) ∧ tp j a = x ∧ α ⊆ rk ‘ (bt j a) := fun α x hx hαx => by
    obtain ⟨y, -, hyx, hαy⟩ := ((hrk.2.2 x hx).2 α).1 hαx
    obtain ⟨⟨hy, -⟩, z, hz, hyz⟩ := (hRel _ _).1 hyx
    obtain ⟨h₁, h₂, h₃⟩ := link_spec hjc hy hx hz
    have ha := rpair_mem hjc (rpair_mem hjc hy hx) hz
    refine ⟨_, ha, fun n hn => (hLs n hn _).2 ⟨ha, by rw [h₃]; exact hyz n hn⟩, h₂, ?_⟩
    rw [h₁]
    have := ho y hy
    rcases mem_succ_iff.1 hαy with rfl | h'
    exacts [subset_refl _, IsOrdinal.toIsTransitive.transitive _ h']
  -- every rank has a code in `OD p`
  have hex : ∀ α ∈ range rk, ∃ B, B ⊆ (ω : M) ^ (ω : M) ∧ B ∈ OD p ∧ CodesExact j Ls rk α B := by
    intro α hα
    obtain ⟨m, hm, D, hDp, hD, hDe⟩ :=
      exists_exact_OD h hM hR hjp hFp hLsI ho hlink (hdown α) (hval α hα)
    have hmp := ordinal_mem_OD p (IsOrdinal.nat hm)
    obtain ⟨B, hBp, hB⟩ := (OD.isDefClosed p).sep_mem (P := fun w => tag j w = m ∧ nth j w 1 ∈ D)
      (by clear * - hmp hDp hjp; kdefinability) (reals_mem_OD p)
    exact ⟨B, fun w hw => ((hB w).1 hw).1, hBp, m, hm, D, hD, hB, hDe⟩
  -- the sets of reals in `OD p` inject into `lam`
  obtain ⟨i₀, hi₀⟩ := hcut.exists_injection_OD hK hM (hR.ad hM) (hR.dcReal hM) hp
  have hd := codesExact_definable j Ls rk
  refine exists_injection_of_codes hcut.ord (fun α B => B ⊆ (ω : M) ^ (ω : M) ∧ B ∈ OD p ∧
    CodesExact j Ls rk α B) (by clear * - hd; definability) hex
    (fun α _ B hB => (hi₀ B hB.1 hB.2.1).1) fun α _ β _ B B' hB hB' he => ?_
  obtain rfl := (hi₀ B hB.1 hB.2.1).2 B' hB'.1 hB'.2.1 he
  exact hB.2.2.unique ho hjc hB'.2.2

end ADPlus
