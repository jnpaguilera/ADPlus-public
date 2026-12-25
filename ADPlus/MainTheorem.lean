import ADPlus.SuslinAll
import ADPlus.GenericEmbeddings

/-!
# The main theorem

`mainStatement`: in every model of ZF + `AD_ℝ` every set of reals is Suslin and `AD⁺` holds.

`zf_derives_main`: the first-order sentence `AD_ℝ → (every set of reals is Suslin ∧ AD⁺)` is
derivable from ZF. The passage from arbitrary models to derivability is Gödel's completeness
theorem, as proved in the Foundation library.

Nothing is assumed: no background theorem appears as a hypothesis, and the only axioms used are
those of Lean's own logic. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

/-- Generic embeddings exist in every model of ZF + `AD_ℝ`. -/
theorem ADReal.embeddingsExist {M : Type u} [setLang.Structure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (hM : M ⊨ ZF)
    (hR : ADReal M) : EmbeddingsExist M := by
  intro j c F p Bs B h hj hc hF hBs hB hBp
  obtain ⟨H, Γ, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_generic_embeddings hM (hR.ad hM) (hR.dcReal hM) h hj hc hF hBs hB hBp
  have hkc : KElem (RealOD p) c := .of_mem (OD_subset_RealOD p hc)
  exact ⟨H, Γ, emb c, by clear * - hkc; kdefinability,
    ⟨h₁, fun u hu z hz => (h₂ u hu).1.mem z hz, fun u hu => (h₂ u hu).2, h₃,
      fun n hn => (h₄ n hn).2, h₅⟩⟩

/-- **Main theorem.** In every model of ZF + `AD_ℝ`, every set of reals is Suslin and `AD⁺` holds.
-/
theorem mainStatement : MainStatement.{u} := fun _ _ _ hM hR => by
  have := ToFoundation.models_ZF hM
  exact hR.main_of_embeddingsExist (hR.embeddingsExist hM) hM

/-- In every model of ZF + `AD_ℝ`, every set of reals is `κ`-Suslin for some infinite cardinal
`κ < Θ`. -/
theorem suslinStatement : SuslinStatement.{u} := fun _ _ _ hM hR => by
  have := ToFoundation.models_ZF hM
  intro R A hRr hA
  obtain rfl := isReals_iff.1 hRr
  obtain ⟨lam, h₁, ⟨-, h₂⟩, h₃⟩ := hR.isSuslin_of_embeddingsExist (hR.embeddingsExist hM)
      hM fun x hx => hA x hx
  refine ⟨lam, h₁, h₂.resolve_left fun he => ?_, h₃⟩
  -- an infinite cardinal is not empty
  obtain ⟨-, ⟨w, hw, hwl⟩, -⟩ := h₁
  obtain rfl := isOmega_iff.1 hw
  exact he 0 (hwl 0 (mem_iff_mem.2 zero_mem_ω))

/-- **The derivation**: ZF proves `AD_ℝ → (every set of reals is Suslin ∧ AD⁺)`. -/
theorem zf_derives_main : 𝗭𝗙 ⊢ ToFoundation.toSentence ToFoundation.mainSentence :=
  ToFoundation.mainStatement_iff_derivable_zf.1 mainStatement

end ADPlus
