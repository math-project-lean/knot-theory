import Pro002Resume.SignedChartStructure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionReadouts

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionReadouts
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Pro002Resume.ActualSignedCompletion

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

/-- The prescribed-chart interface for the constructed original ambient geometry. -/
def ambientData (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    SignedChartStructure.Data (E := Model 4) s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact {
    charts := (signCompletionGeometry G s).ambientCharts
    chartAt_eq := fun q => rfl
    isManifold := (signCompletionGeometry G s).ambientManifold }

/-- The interface uses the actual induced Complement atlas of the constructed
original Completion.Geometry. No equality with a maximal atlas is assumed. -/
def complementData (G : Completion.Geometry d) (s : Completion.Ambient d → Bool) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    SignedChartStructure.Data (E := Model 4)
      (fun q : ASDGeometry.Complement G => s q.val) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  exact {
    charts := ASDGeometry.complementCharts (signCompletionGeometry G s)
    chartAt_eq := actual_signed_completion_original_chartAt G s
    isManifold := ASDGeometry.complementManifold (signCompletionGeometry G s) }

end Pro002Resume.ActualSignedCompletion
