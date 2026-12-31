import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletionMapsStaySmoothOnTheSameAtlas

/-- The literal completion maps retain their analytic properties in the
new charted-space structure on the same ambient manifold. -/
theorem the_original_completion_maps_stay_smooth_on_the_same_atlas :
    ∀ (K : Representative) (d : ImmersedDisk K) (G : Completion.Geometry d)
      (B : ChartedSpace (Model 4) (Completion.Ambient d)),
      (letI := B; IsManifold (𝓡 4) ∞ (Completion.Ambient d)) →
      B.atlas = G.ambientCharts.atlas →
      letI := B
      letI := G.surfaceCharts
      IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) ∧
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) ∧
      IsImmersion (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) ∧
      IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerSeam d) ∧
      IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerSeam d) ∧
      IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerOpenEnd d) ∧
      IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerOpenEnd d) := by
  intro K d G B hB hAtlas
  let _ := B
  let _ := G.surfaceCharts
  obtain ⟨e, he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      (Completion.Ambient d) G.ambientCharts B G.ambientManifold hAtlas
  have he_apply (q : Completion.Ambient d) : e q = q :=
    congrArg (fun j : Completion.Ambient d ≃ Completion.Ambient d => j q) he
  have he_comp {X : Type} (f : X → Completion.Ambient d) : (e ∘ f) = f :=
    funext fun x => he_apply (f x)
  have transfer_immersion {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
      (I : ModelWithCorners ℝ E H) {f : X → Completion.Ambient d}
      (hf : @IsImmersion ℝ _ E (Model 4) _ _ _ _ H _ (Model 4) _ I (𝓡 4)
        X _ _ (Completion.Ambient d) _ G.ambientCharts ∞ f) :
      IsImmersion I (𝓡 4) ∞ f :=
    (@IsImmersion.comp_diffeomorph ℝ _ E (Model 4) _ _ _ _ H _ (Model 4) _
      I (𝓡 4) X _ _ (Completion.Ambient d) _ G.ambientCharts ∞ f
      (Completion.Ambient d) _ B hB hf e).congr (he_comp f)
  have hIdentitySmooth :=
    @Diffeomorph.contMDiff ℝ _ (Model 4) _ _ (Model 4) _ _
      (Model 4) _ (Model 4) _ (𝓡 4) (𝓡 4)
      (Completion.Ambient d) _ G.ambientCharts (Completion.Ambient d) _ B ∞ e
  have hCoreSmooth : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) := by
    have hComp : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (e ∘ Completion.ambientCore d) :=
      @ContMDiff.comp ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _
        (Model 4) _ _ (Model 4) _ (𝓡 4) _ _
        (Model 4) _ _ (Model 4) _ (𝓡 4) _ _
        _ G.ambientCharts B _ ∞ _ hIdentitySmooth G.ambientCore_smooth
    simpa only [he_comp (Completion.ambientCore d)] using hComp
  have hSurface : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) := by
    have hOldImmersion : letI := G.ambientCharts
        IsImmersion (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) := by
      let _ := G.ambientCharts
      exact G.surfaceEmbedding.isImmersion
    refine ⟨transfer_immersion (𝓡 2) hOldImmersion, ?_⟩
    let _ := G.ambientCharts
    exact G.surfaceEmbedding.isEmbedding
  exact ⟨hSurface, hCoreSmooth,
    transfer_immersion (𝓡∂ 4) G.ambientCore_immersion,
    transfer_immersion Completion.ambientEndModel G.outerSeam_immersion,
    transfer_immersion Completion.ambientEndModel G.innerSeam_immersion,
    transfer_immersion Completion.ambientEndModel G.outerOpenEnd_immersion,
    transfer_immersion Completion.ambientEndModel G.innerOpenEnd_immersion⟩

#print axioms the_original_completion_maps_stay_smooth_on_the_same_atlas

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletionMapsStaySmoothOnTheSameAtlas
