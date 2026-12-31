import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionNormalCharts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartTangent (sign)
open Pro002Resume.SignChartReselection
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionNormalCharts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionPhysicalVectors

section LocalDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hOld : IsManifold 𝓘(ℝ,E) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace N] [ChartedSpace H N]

/-- Local smoothness at the actual point suffices for the derivative sign
formula; a partial normal chart need not extend to a globally smooth map. -/
theorem actual_mfderiv_into_signedCharts_of_contMDiffAt
    (s : M → Bool) (f : N → M) (x : N) (hf : ContMDiffAt J 𝓘(ℝ,E) ∞ f x) :
    let old := mfderiv J 𝓘(ℝ,E) f x
    letI := signChartedSpace (E := E) s
    mfderiv J 𝓘(ℝ,E) f x = sign (s (f x)) • old := by
  dsimp only
  let oldWritten := writtenInExtChartAt J 𝓘(ℝ,E) x f
  have hdOld := hf.mdifferentiableAt (by simp)
  have hOldFormula := hdOld.mfderiv_abuse
  have hScalar := fderivWithin_fun_const_smul
    (J.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self (chartAt H x x)))
    hdOld.differentiableWithinAt_writtenInExtChartAt (sign (s (f x)))
  have hlocal := (contMDiffWithinAt_iff_target_of_mem_maximalAtlas
    (s := univ) (f := f) (selectedChart_mem_maximalAtlas (E := E) s (f x))
    (show f x ∈ (selectedChart (E := E) s (f x)).source by simp)).mp hf
  have hfNew :
      letI := signChartedSpace (E := E) s
      ContMDiffAt J 𝓘(ℝ,E) ∞ f x := by
    letI := signChartedSpace (E := E) s
    exact contMDiffWithinAt_iff_target.mpr hlocal
  letI := signChartedSpace (E := E) s
  have hdNew := hfNew.mdifferentiableAt (by simp)
  rw [hdNew.mfderiv_abuse, hOldFormula]
  have hWritten : writtenInExtChartAt J 𝓘(ℝ,E) x f =
      fun y => sign (s (f x)) • oldWritten y := rfl
  rw [hWritten]
  exact hScalar

end LocalDerivative

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

theorem same_original_normalChartVector_sign_transport
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (C : ASDGeometry.AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬(z.ofLp 2 = 0 ∧ z.ofLp 3 = 0))
    (u : Model 4) :
    ASDGeometry.normalChartVector (signCompletionGeometry G s) (signCompletionNormalChart G s C)
      z hz hn u = sign (s (C.chart z)) • ASDGeometry.normalChartVector G C z hz hn u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (C.chart : Model 4 → Completion.Ambient d) z :=
    C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)
  have h := actual_mfderiv_into_signedCharts_of_contMDiffAt (𝓡 4) s C.chart z hf
  have hv := congrArg (fun L : Model 4 →L[ℝ] Model 4 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) h
  simp only [ContinuousLinearMap.smul_apply] at hv
  simp only [ASDGeometry.normalChartVector,
    original_complement_inclusion_inverse_is_identity, signCompletionNormalChart_same_chart]
  exact hv

theorem same_original_endPoint_under_signed_completion
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) (side : Bool)
    (p : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ Set.range (Completion.surfaceMap d)) :
    ASDGeometry.endPoint (signCompletionGeometry G s) side p hp = ASDGeometry.endPoint G side p hp := rfl

theorem same_original_endVector_sign_transport
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) (side : Bool)
    (p : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ Set.range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    ASDGeometry.endVector (signCompletionGeometry G s) side p hp u =
      sign (s (ASDGeometry.openEndMap (d := d) side p)) • ASDGeometry.endVector G side p hp u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hf : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (ASDGeometry.openEndMap (d := d) side) := by
    cases side <;> first
      | exact G.outerOpenEnd_immersion.contMDiff
      | exact G.innerOpenEnd_immersion.contMDiff
  have h := Pro002Resume.SignChartMFDeriv.mfderiv_into_signedCharts
    Completion.ambientEndModel s (ASDGeometry.openEndMap (d := d) side) hf p
  have hv := congrArg (fun L : TangentSpace Completion.ambientEndModel p →L[ℝ] Model 4 => L u) h
  simp only [ContinuousLinearMap.smul_apply] at hv
  simp only [ASDGeometry.endVector, original_complement_inclusion_inverse_is_identity]
  exact hv

theorem same_original_endSpatialVector_under_signed_completion
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) (side : Bool)
    (p : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ Set.range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    ASDGeometry.endSpatialVector (signCompletionGeometry G s) side p hp u =
      ASDGeometry.endSpatialVector G side p hp u := rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionPhysicalVectors
