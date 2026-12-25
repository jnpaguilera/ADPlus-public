import ADPlus.DecidedSets

/-!
# Category for sets of reals

Countable intersections and countable partitions (`Com.inter`, `AD.exists_com`) in the form used for
the cofinality of the cut. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `D` is a witness for `Com p B`. -/
def RealComWit (D p B : M) : Prop :=
  (∀ n ∈ (ω : M), ∀ q ∈ finSeq (ω : M), p ⊆ q → ∃ d ∈ finSeq (ω : M), q ⊆ d ∧ ⟨n, d⟩ₖ ∈ D) ∧
  ∀ r ∈ (ω : M) ^ (ω : M), p ⊆ r →
    (∀ n ∈ (ω : M), ∃ d ∈ finSeq (ω : M), d ⊆ r ∧ ⟨n, d⟩ₖ ∈ D) → r ∈ B

instance RealComWit.definable : ℒₛₑₜ-relation₃[M] RealComWit := by unfold RealComWit; definability

/-- **Countable intersections**, by countable choice for reals. -/
theorem Com.inter (hDC : DCReal M) {p C : M} (B : M → M) (hB : ℒₛₑₜ-function₁ B)
    (h : ∀ n ∈ (ω : M), Com p (B n))
    (hC : ∀ r ∈ (ω : M) ^ (ω : M), (∀ n ∈ (ω : M), r ∈ B n) → r ∈ C) : Com p C := by
  let A : M := (ω : M) ×ˢ finSeq (ω : M)
  obtain ⟨e, he⟩ : ∃ e : M, IsEnum e A :=
    exists_isEnum_prod ⟨_, isEnum_omega⟩ (exists_enumeration (M := M))
  obtain ⟨g, hg⟩ : ∃ g : M, IsEnum g ((ω : M) ×ˢ (ω : M)) :=
    exists_isEnum_prod ⟨_, isEnum_omega⟩ ⟨_, isEnum_omega⟩
  obtain ⟨f, hf, hfs⟩ := hDC.exists_seq (fun n r => r ∈ (ω : M) ^ (ω : M) ∧
      RealComWit (subsetOf e A r) p (B n)) (by clear * - hB; definability) (fun n hn => by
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

/-- If countably many sets cover the reals, one of them is comeager in some basic open set. -/
theorem AD.exists_com (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (B : M → M)
    (hB : ℒₛₑₜ-function₁ B) (h : ∀ r ∈ (ω : M) ^ (ω : M), ∃ m ∈ (ω : M), r ∈ B m) :
    ∃ m ∈ (ω : M), ∃ p ∈ finSeq (ω : M), Com p (B m) := by
  by_contra! hcon
  have h₁ : ∀ m ∈ (ω : M), Com ∅ (((ω : M) ^ (ω : M)) \ B m) := fun m hm => by
    refine (hAD.com_or hM _).resolve_right ?_
    rintro ⟨p, hp, h₂⟩
    exact hcon m hm p hp (h₂.mono_right fun r hr hrω => by
      by_contra h₃; exact (mem_sdiff_iff.1 hr).2 (mem_sdiff_iff.2 ⟨hrω, h₃⟩))
  obtain ⟨r, hr, -⟩ := (Com.inter hDC (C := (∅ : M)) (fun m => ((ω : M) ^ (ω : M)) \ B m)
    (by clear * - hB; definability) h₁ fun r hr h₂ => by
      obtain ⟨m, hm, hrm⟩ := h r hr
      exact absurd hrm (mem_sdiff_iff.1 (h₂ m hm)).2).nonempty (empty_mem_finSeq _)
  exact not_mem_empty hr

end ADPlus
