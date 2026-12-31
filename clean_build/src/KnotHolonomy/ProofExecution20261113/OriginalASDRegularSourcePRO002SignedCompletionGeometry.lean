import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AmbientOrientationSignTransport

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartReselection
open Pro002Resume.ChartReselection
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AmbientOrientationSignTransport

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

/-- A genuine original Completion.Geometry after arbitrary ambient sign
reselection. The original topological maps, surface charts, and numerical
ambient orientation form are retained. This constructs Completion only;
it does not construct or validate an ASDSetup.Raw or the V003 SOURCE. -/
def signCompletionGeometry (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) :
    Completion.Geometry d := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let choose := selectedChart (E := Model 4) s
  have hSource : ∀ q, q ∈ (choose q).source := fun q => by simp [choose]
  have hAtlas : ∀ q, choose q ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) :=
    selectedChart_mem_maximalAtlas (E := Model 4) s
  refine {
    ambientT2 := G.ambientT2
    ambientSecondCountable := G.ambientSecondCountable
    ambientCharts := signChartedSpace (E := Model 4) s
    ambientManifold := signChartedSpace_isManifold (E := Model 4) s
    surfaceT2 := G.surfaceT2
    surfaceSecondCountable := G.surfaceSecondCountable
    surfaceCharts := G.surfaceCharts
    surfaceManifold := G.surfaceManifold
    surfaceEmbedding := isSmoothEmbedding_into_selectedCharts_model (𝓡 2)
      choose hSource hAtlas (Completion.surfaceMap d) G.surfaceEmbedding
    surfaceClosed := G.surfaceClosed
    ambientOrientation := signTransportAmbientOrientation G.ambientOrientation s
    surfaceOrientation := G.surfaceOrientation
    ambientCore_smooth := contMDiff_into_selectedCharts_model (modelWithCornersEuclideanHalfSpace 4)
      choose hSource hAtlas (Completion.ambientCore d) G.ambientCore_smooth
    surfaceCore_smooth := G.surfaceCore_smooth
    ambientCore_immersion := isImmersion_into_selectedCharts_model (modelWithCornersEuclideanHalfSpace 4)
      choose hSource hAtlas (Completion.ambientCore d) G.ambientCore_immersion
    surfaceCore_immersion := G.surfaceCore_immersion
    outerSeam_immersion := isImmersion_into_selectedCharts_model Completion.ambientEndModel
      choose hSource hAtlas (Completion.outerSeam d) G.outerSeam_immersion
    innerSeam_immersion := isImmersion_into_selectedCharts_model Completion.ambientEndModel
      choose hSource hAtlas (Completion.innerSeam d) G.innerSeam_immersion
    outerSeam_openEmbedding := G.outerSeam_openEmbedding
    innerSeam_openEmbedding := G.innerSeam_openEmbedding
    outerSurfaceSeam_immersion := G.outerSurfaceSeam_immersion
    innerSurfaceSeam_immersion := G.innerSurfaceSeam_immersion
    outerSurfaceSeam_openEmbedding := G.outerSurfaceSeam_openEmbedding
    innerSurfaceSeam_openEmbedding := G.innerSurfaceSeam_openEmbedding
    outerOpenEnd_immersion := isImmersion_into_selectedCharts_model Completion.ambientEndModel
      choose hSource hAtlas (Completion.outerOpenEnd d) G.outerOpenEnd_immersion
    innerOpenEnd_immersion := isImmersion_into_selectedCharts_model Completion.ambientEndModel
      choose hSource hAtlas (Completion.innerOpenEnd d) G.innerOpenEnd_immersion
    outerOpenEnd_openEmbedding := G.outerOpenEnd_openEmbedding
    innerOpenEnd_openEmbedding := G.innerOpenEnd_openEmbedding
    outerOpenSurfaceEnd_immersion := G.outerOpenSurfaceEnd_immersion
    innerOpenSurfaceEnd_immersion := G.innerOpenSurfaceEnd_immersion
    outerOpenSurfaceEnd_openEmbedding := G.outerOpenSurfaceEnd_openEmbedding
    innerOpenSurfaceEnd_openEmbedding := G.innerOpenSurfaceEnd_openEmbedding
    outerOpenEnd_surface_preimage := G.outerOpenEnd_surface_preimage
    innerOpenEnd_surface_preimage := G.innerOpenEnd_surface_preimage
    ambientOrientation_core := ?_
    surfaceOrientation_core := G.surfaceOrientation_core }
  intro p v hp
  have hder := Pro002Resume.SignChartMFDeriv.mfderiv_into_signedCharts
    (modelWithCornersEuclideanHalfSpace 4) s (Completion.ambientCore d) G.ambientCore_smooth p
  dsimp only at hder
  change 0 < G.ambientOrientation.topForm (Completion.ambientCore d p) (fun i => _)
  rw [hder]
  simp only [ContinuousLinearMap.smul_apply]
  have hcancel := alternating_four_sign_invariant
    (G.ambientOrientation.topForm (Completion.ambientCore d p))
    (fun i => (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
      (Completion.ambientCore d) p) (v i)) (s (Completion.ambientCore d p))
  exact lt_of_lt_of_eq (G.ambientOrientation_core p v hp) hcancel.symm

theorem signCompletionGeometry_ambientCharts (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) :
    (signCompletionGeometry G s).ambientCharts =
      @signChartedSpace (Model 4) (Completion.Ambient d) _ _ _
        G.ambientCharts G.ambientManifold s := rfl

theorem signCompletionGeometry_surfaceCharts (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) :
    (signCompletionGeometry G s).surfaceCharts = G.surfaceCharts := rfl

theorem signCompletionGeometry_same_numerical_orientation (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) (q : Completion.Ambient d) (v : Fin 4 → Model 4) :
    @SmoothOrientation.topForm 4 (Completion.Ambient d) _
      (signCompletionGeometry G s).ambientCharts (signCompletionGeometry G s).ambientOrientation q v =
      @SmoothOrientation.topForm 4 (Completion.Ambient d) _ G.ambientCharts G.ambientOrientation q v := rfl

theorem signCompletionGeometry_same_complement_open (G : Completion.Geometry d)
    (s : Completion.Ambient d → Bool) :
    (signCompletionGeometry G s).complementOpen = G.complementOpen := rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry
