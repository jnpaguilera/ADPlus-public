import ADPlus.Degrees
import ADPlus.DefinitionChecks

/-!
# Ordinal functions on degrees, modulo the cone measure

An ordinal-valued function on the reals is *invariant* if it has equal values at equivalent reals.
Two such functions are compared by their values on a cone. Under `AD` this is a linear order, up to
equality on a cone (`IsDegSys.trichotomy`). Under `DC` it is wellfounded on every set of invariant
functions (`IsDegSys.wf_coneLT`), since countably many cones have a common point. This is the
ordinal ultrapower by the cone measure; the ordinal represented by `g` is its rank in this relation.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `g` has equal values at equivalent reals. -/
def Invariant (F g : M) : Prop := ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M),
  RLe F x y → RLe F y x → g ‘ x = g ‘ y

instance invariant_definable : ℒₛₑₜ-relation[M] Invariant := by unfold Invariant; definability

instance {K : Set M} : KDef₂ K (Invariant : M → M → Prop) := by unfold Invariant; kdefinability

/-- `g(x) < g'(x)` for all `x` in some cone. -/
def ConeLT (F g g' : M) : Prop := OnCone F fun x => g ‘ x ∈ g' ‘ x

instance coneLT_definable : ℒₛₑₜ-relation₃[M] ConeLT := by unfold ConeLT OnCone; definability

instance {K : Set M} : KDef₃ K (ConeLT : M → M → M → Prop) := by unfold ConeLT OnCone; kdefinability

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

/-- **Trichotomy** for invariant functions with ordinal values. -/
theorem trichotomy (hM : M ⊨ ZF) (hAD : AD M) {g g' : M} (hg : Invariant F g) (hg' : Invariant F g')
    (ho : ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (g ‘ x))
        (ho' : ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (g' ‘ x)) :
    ConeLT F g g' ∨ (OnCone F fun x => g ‘ x = g' ‘ x) ∨ ConeLT F g' g := by
  rcases h.cone_or hM hAD (fun x => g ‘ x ∈ g' ‘ x) (by clear * -; definability)
    (fun x hx y hy hxy hyx h' => by rwa [← hg x hx y hy hxy hyx, ← hg' x hx y hy hxy hyx])
        with h₁ | h₁
  · exact .inl h₁
  rcases h.cone_or hM hAD (fun x => g ‘ x = g' ‘ x) (by clear * -; definability)
    (fun x hx y hy hxy hyx h' => by rwa [← hg x hx y hy hxy hyx, ← hg' x hx y hy hxy hyx])
        with h₂ | h₂
  · exact .inr (.inl h₂)
  · refine .inr (.inr ((h.cone_and h₁ h₂).mono fun x hx hh => ?_))
    have := ho x hx
    have := ho' x hx
    rcases IsOrdinal.mem_trichotomy (α := g ‘ x) (β := g' ‘ x) with h' | h' | h'
    · exact absurd h' hh.1
    · exact absurd h' hh.2
    · exact h'

lemma coneLT_irrefl {g : M} : ¬ ConeLT F g g := fun ⟨r, hr, h'⟩ =>
  mem_irrefl _ (h' r hr (h.refl hr))

/-- **Wellfoundedness of the ordinal ultrapower**, under `DC`. -/
theorem wf_coneLT (hDC : DC M) (hDCR : DCReal M) {X E : M}
    (hX : ∀ g ∈ X, ∀ x ∈ (ω : M) ^ (ω : M), IsOrdinal (g ‘ x))
    (hE : ∀ g g', ⟨g, g'⟩ₖ ∈ E → ConeLT F g g') : WellFoundedOn X E := by
  intro S hS hne
  by_contra hcon
  push Not at hcon
  -- a descending sequence
  obtain ⟨E', hE'⟩ := separation_exists (S ×ˢ S) (fun p => ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ ∈ E)
    (by clear * -; definability)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, hf, -, hfE⟩ := hDC.exists_chain_from (E := E') ha fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hcon x hx
    exact ⟨y, hy, (hE' _).2 ⟨kpair_mem_iff.2 ⟨hx, hy⟩, by simpa using hyx⟩⟩
  have hlt : ∀ n ∈ (ω : M), ConeLT F (f ‘ (succ n)) (f ‘ n) := fun n hn =>
    hE _ _ (by simpa using ((hE' _).1 (hfE n hn)).2)
  -- one real in all the cones
  obtain ⟨r, hr, h'⟩ := h.cone_forall hDCR (fun n x => (f ‘ (succ n)) ‘ x ∈ (f ‘ n) ‘ x)
    (by clear * -; definability) hlt
  have hd := h' r hr (h.refl hr)
  obtain ⟨n, hn, hmin⟩ := exists_least_value (S := (ω : M)) (fun n => (f ‘ n) ‘ r)
    (by clear * -; definability) (fun n hn => hX _ (hS _ (value_mem hf hn)) r hr) ⟨0, zero_mem_ω⟩
  exact hmin _ (ω_succ_closed hn) (hd n hn)

end IsDegSys

end ADPlus
