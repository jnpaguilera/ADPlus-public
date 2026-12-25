import ADPlus.NormalMeasure
import ADPlus.Trace

/-!
# Definability from almost all traces

* `IsDegSys.alm_trichotomy`, `IsDegSys.alm_wf`: ordinal valued functions of countable sets of reals
  are linearly ordered by "smaller for almost all `s`", and this order is wellfounded on every image
of the reals (`DC_ℝ`).
* `IsDegSys.mem_OD_of_alm`: if `B ∩ s` is definable from `⟨q, s⟩` and ordinals for almost all
  countable sets `s` of reals, then `B` is definable from `q` and ordinals.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The least index of `C` in the enumeration of `OD p`. -/
noncomputable def odIdx (p C : M) : M := the fun ξ => IsOrdinal ξ ∧ C = enum p ξ ∧ ∀ η ∈ ξ,
    C ≠ enum p η

instance odIdx.kdefinable {K : Set M} : KFun₂ K (odIdx : M → M → M) :=
  KFun.the (P := fun v ξ => IsOrdinal ξ ∧ v 1 = enum (v 0) ξ ∧ ∀ η ∈ ξ, v 1 ≠ enum (v 0) η)
      (by kdefinability)

instance odIdx.definable : ℒₛₑₜ-function₂[M] odIdx := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma odIdx_spec {p C : M} (hC : C ∈ OD p) : IsOrdinal (odIdx p C) ∧ C = enum p (odIdx p C) ∧
    ∀ η ∈ odIdx p C, C ≠ enum p η := by
  obtain ⟨ξ, hξ, h⟩ := hC
  obtain ⟨η, ⟨h₁, h₂, h₃⟩, hu⟩ := exists_least_ordinal (fun ξ => C = enum p ξ) (by definability)
      ⟨ξ, hξ, h⟩
  have : odIdx p C = η := the_eq ⟨h₁, h₂, h₃⟩ fun z hz => hu z hz
  rw [this]; exact ⟨h₁, h₂, h₃⟩

lemma odIdx_inj {p C C' : M} (hC : C ∈ OD p) (hC' : C' ∈ OD p) (h : odIdx p C = odIdx p C')
    : C = C' :=
  (odIdx_spec hC).2.1.trans (h ▸ (odIdx_spec hC').2.1.symm)

/-- An index is always an ordinal: it is `∅` for sets outside `OD p`. -/
lemma odIdx_ordinal (p C : M) : IsOrdinal (odIdx p C) := by
  by_cases hC : C ∈ OD p
  · exact (odIdx_spec hC).1
  · have h' : ¬ ∃! ξ : M, IsOrdinal ξ ∧ C = enum p ξ ∧ ∀ η ∈ ξ, C ≠ enum p η :=
      fun ⟨ξ, hξ, _⟩ => hC ⟨ξ, hξ.1, hξ.2.1⟩
    have : odIdx p C = ∅ := by unfold odIdx the; exact dite_eq_right h'
    rw [this]; exact IsOrdinal.empty

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

/-- **Trichotomy** for ordinal valued functions of countable sets. -/
lemma alm_trichotomy (hM : M ⊨ ZF) (hR : ADReal M) {g g' : M → M} (hg : ℒₛₑₜ-function₁ g)
    (hg' : ℒₛₑₜ-function₁ g')
    (ho : ∀ s, IsOrdinal (g s)) (ho' : ∀ s, IsOrdinal (g' s)) :
    (Alm j F fun s => g s = g' s) ∨ (Alm j F fun s => g s ∈ g' s) ∨ Alm j F fun s => g' s ∈ g s :=
        by
  rcases hR.alm_or hM (j := j) (F := F) (fun s => g s = g' s) (by clear * - hg hg'; definability)
      with h₁ | h₁
  · exact .inl h₁
  rcases hR.alm_or hM (j := j) (F := F) (fun s => g s ∈ g' s) (by clear * - hg hg'; definability)
      with h₂ | h₂
  · exact .inr (.inl h₂)
  · refine .inr (.inr ((h.alm_and h₁ h₂).mono fun s _ hh => ?_))
    have := ho s
    have := ho' s
    rcases IsOrdinal.mem_trichotomy (α := g s) (β := g' s) with h' | h' | h'
    · exact absurd h' hh.2
    · exact absurd h' hh.1
    · exact h'

/-- The order "smaller for almost all `s`" is wellfounded on every set in which serial relations
have infinite chains. -/
lemma alm_wf_of_chain (hM : M ⊨ ZF) (hR : ADReal M) (G : M → M → M) (hG : ℒₛₑₜ-function₂ G)
    (ho : ∀ a s, IsOrdinal (G a s)) {X : M} (hX : ∀ E : M, (∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ E) →
      ∃ f ∈ X ^ (ω : M), ∀ n ∈ (ω : M), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ E) :
    ∃ z ∈ X, ∀ y ∈ X, ¬ Alm j F fun s => G y s ∈ G z s := by
  by_contra! hcon
  have hd : ℒₛₑₜ-relation (fun y z => Alm j F fun s => G y s ∈ G z s) := by
    unfold Alm; clear * - hG; definability
  obtain ⟨E, hE⟩ := separation_exists (X ×ˢ X)
    (fun p => Alm j F fun s => G (kpair.π₂ p) s ∈ G (kpair.π₁ p) s) (by clear * - hd; definability)
  obtain ⟨f, hf, hfE⟩ := hX E fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hcon x hx
    exact ⟨y, hy, (hE _).2 ⟨kpair_mem_iff.2 ⟨hx, hy⟩, by simpa using hyx⟩⟩
  have hlt : ∀ n ∈ (ω : M), Alm j F fun s => G (f ‘ (succ n)) s ∈ G (f ‘ n) s := fun n hn => by
    simpa using ((hE _).1 (hfE n hn)).2
  have hall := h.alm_nat hM hR (fun s n => G (f ‘ (succ n)) s ∈ G (f ‘ n) s)
    (by clear * - hG; definability) hlt
  refine h.alm_false (hall.mono fun s _ hs => ?_)
  obtain ⟨n, hn, hmin⟩ := exists_least_value (S := (ω : M)) (fun n => G (f ‘ n) s)
    (by clear * - hG; definability) (fun n _ => ho _ _) ⟨0, zero_mem_ω⟩
  exact hmin _ (ω_succ_closed hn) (hs n hn)

/-- **Wellfoundedness** of the order "smaller for almost all `s`" on images of the reals. -/
lemma alm_wf (hM : M ⊨ ZF) (hR : ADReal M) (G : M → M → M) (hG : ℒₛₑₜ-function₂ G)
    (ho : ∀ a s, IsOrdinal (G a s)) {X : M} (hX : IsRealImage X) (hne : ∃ x, x ∈ X) :
    ∃ z ∈ X, ∀ y ∈ X, ¬ Alm j F fun s => G y s ∈ G z s :=
  h.alm_wf_of_chain hM hR G hG ho fun E hE => (hR.dcReal hM).chain hX E hne hE

/-- Two sets of reals that have the same trace on almost all countable sets are equal. -/
lemma eq_of_alm {B B' : M} (hB : B ⊆ (ω : M) ^ (ω : M)) (hB' : B' ⊆ (ω : M) ^ (ω : M))
    (h' : Alm j F fun s => B ∩ s = B' ∩ s) : B = B' := by
  have key : ∀ z ∈ (ω : M) ^ (ω : M), (z ∈ B ↔ z ∈ B') := fun z hz => by
    by_contra hcon
    refine h.alm_false ((h.alm_and h' (alm_mem hz)).mono fun s _ ⟨h₁, h₂⟩ => hcon ?_)
    have : z ∈ B ∩ s ↔ z ∈ B' ∩ s := by rw [h₁]
    simpa [h₂] using this
  ext z
  exact ⟨fun hz => (key z (hB z hz)).1 hz, fun hz => (key z (hB' z hz)).2 hz⟩

/-- **Definability from almost all traces.** -/
theorem mem_OD_of_alm (hM : M ⊨ ZF) (hR : ADReal M) {q B : M} (hj : j ∈ OD q) (hF : F ∈ OD q)
    (hB : B ⊆ (ω : M) ^ (ω : M)) (h' : Alm j F fun s => B ∩ s ∈ OD ⟨q, s⟩ₖ) : B ∈ OD q := by
  have hAD := hR.ad hM
  have hDC := hR.dcReal hM
  have hK := OD.isDefClosed (q : M)
  have hq := self_mem_OD (q : M)
  have ho : ∀ α : M, IsOrdinal α → α ∈ OD q := fun α hα => ordinal_mem_OD _ hα
  obtain ⟨ρ, hρ⟩ := hAD.exists_isWRk hM hDC
  have hρK : ρ ∈ OD q := hK.mem_of_unique (P := IsWRk) inferInstance hρ fun ρ' h' =>
      h'.eq hM hAD hDC hρ
  have hjK : KElem (OD q) j := .of_mem hj
  have hFK : KElem (OD q) F := .of_mem hF
  have hqK : KElem (OD q) q := .of_mem hq
  have h₁ : KDef₁ (OD q) (fun B' => Alm j F fun s => B' ∩ s ∈ OD ⟨q, s⟩ₖ) :=
    Alm.kdefinable hjK hFK (P := fun s B' => B' ∩ s ∈ OD ⟨q, s⟩ₖ) (by clear * - hqK; kdefinability)
  have h₂ : KDef₂ (OD q) (fun B' B'' => Alm j F fun s => odIdx ⟨q, s⟩ₖ (B' ∩ s)
      ∈ odIdx ⟨q, s⟩ₖ (B'' ∩ s)) := by
    unfold Alm; clear * - hqK hjK hFK; kdefinability
  obtain ⟨X, hXK, hX⟩ := hK.sep_mem (A := ℘ ((ω : M) ^ (ω : M))) (P := fun B' => ρ ‘ B' ⊆ ρ ‘ B ∧
    Alm j F fun s => B' ∩ s ∈ OD ⟨q, s⟩ₖ) (by
      have hβ : KElem (OD q) (ρ ‘ B) := .of_mem (ho _ (hρ.isOrdinal hB))
      have hρ' : KElem (OD q) ρ := .of_mem hρK
      generalize ρ ‘ B = β at hβ ⊢
      clear * - hβ h₁ hρ'
      exact KDef.and (by kdefinability) h₁) (powerReals_mem hK)
  have hsub : ∀ B' ∈ X, B' ⊆ (ω : M) ^ (ω : M) := fun B' hB' => mem_power_iff.1 ((hX B').1 hB').1
  have hXim : IsRealImage X := hρ.isRealImage_le hM hAD hDC hB fun A hA =>
      ⟨hsub A hA, ((hX A).1 hA).2.1⟩
  refine hK.subset_of_wf ho hXK _ h₂ (fun a ha b hb => ?_) (fun S hS hne =>
    h.alm_wf hM hR (fun B' s => odIdx ⟨q, s⟩ₖ (B' ∩ s)) (by clear * -; definability)
        (fun _ _ => odIdx_ordinal _ _)
      (hXim.mono hS) hne) B ((hX B).2 ⟨mem_power_iff.2 hB, subset_refl _, h'⟩)
  rcases h.alm_trichotomy hM hR (g := fun s => odIdx ⟨q, s⟩ₖ (a ∩ s))
      (g' := fun s => odIdx ⟨q, s⟩ₖ (b ∩ s))
    (by clear * -; definability) (by clear * -; definability) (fun _ => odIdx_ordinal _ _)
    (fun _ => odIdx_ordinal _ _) with h₃ | h₃ | h₃
  · refine .inl (h.eq_of_alm (hsub a ha) (hsub b hb) ?_)
    exact (h.alm_and h₃ (h.alm_and ((hX a).1 ha).2.2 ((hX b).1 hb).2.2)).mono fun s _ ⟨h₄, h₅, h₆⟩
        =>
      odIdx_inj h₅ h₆ h₄
  · exact .inr (.inl h₃)
  · exact .inr (.inr h₃)

end IsDegSys

end ADPlus
