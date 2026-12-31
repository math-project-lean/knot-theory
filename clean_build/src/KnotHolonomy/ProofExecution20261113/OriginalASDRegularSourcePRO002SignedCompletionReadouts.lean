import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002InducedSubtypeSignTransport

noncomputable section
open Set Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartTangent (sign signChart)
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002InducedSubtypeSignTransport

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionReadouts

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

theorem actual_signed_completion_induces_the_signed_subtype_charts
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.complementCharts (signCompletionGeometry G s) =
      inducedSignedCharts (E := Model 4) s G.complementOpen := rfl

theorem actual_signed_completion_original_chartAt
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (a : ASDGeometry.Complement G) :
    @chartAt (Model 4) _ (ASDGeometry.Complement G) _
      (ASDGeometry.complementCharts (signCompletionGeometry G s)) a =
      (@chartAt (Model 4) _ (ASDGeometry.Complement G) _ (ASDGeometry.complementCharts G) a).trans
        (signChart (s a.val)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actual_induced_chartAt_eq (E := Model 4) s G.complementOpen a

/-- The actual parent tangent readout for the constructed original
Completion.Geometry, with no unconstructed second geometry parameter. -/
theorem actual_signed_completion_original_tangent_readout
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (a q : ASDGeometry.Complement G)
    (hq : q ∈ (@chartAt (Model 4) _ (ASDGeometry.Complement G) _
      (ASDGeometry.complementCharts G) a).source) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    let old := (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q
    letI : ChartedSpace (Model 4) (ASDGeometry.Complement G) :=
      ASDGeometry.complementCharts (signCompletionGeometry G s)
    letI : IsManifold (𝓡 4) ∞ (ASDGeometry.Complement G) :=
      ASDGeometry.complementManifold (signCompletionGeometry G s)
    (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q =
      (sign (s a.val) * sign (s q.val)) • old := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actual_induced_tangent_readout_transport (E := Model 4) s G.complementOpen a q hq

theorem actual_signed_completion_original_tangent_return
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (a q : ASDGeometry.Complement G)
    (hq : q ∈ (@chartAt (Model 4) _ (ASDGeometry.Complement G) _
      (ASDGeometry.complementCharts G) a).source) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    let old := (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q
    letI : ChartedSpace (Model 4) (ASDGeometry.Complement G) :=
      ASDGeometry.complementCharts (signCompletionGeometry G s)
    letI : IsManifold (𝓡 4) ∞ (ASDGeometry.Complement G) :=
      ASDGeometry.complementManifold (signCompletionGeometry G s)
    (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q =
      (sign (s q.val) * sign (s a.val)) • old := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actual_induced_tangent_return_transport (E := Model 4) s G.complementOpen a q hq

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionReadouts
