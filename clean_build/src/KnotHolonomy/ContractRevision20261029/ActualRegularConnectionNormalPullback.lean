import KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
import KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
import KnotHolonomy.ContractRevision20261020.NativeContinuousNormalTensorTransfer

/-!
The full-cover continuous connection is the literal pullback of the SAME
global continuous physical connection at every original off-axis point.
Both continuous tensors are derived from the SAME canonical weak zero
jet. The original metric-volume transfer and continuous uniqueness close
the pointwise statement, including its common chart and quantifiers.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualRegularConnectionNormalPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeContinuousNormalTensorTransfer
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualConnectionCover_eq_regularPullback
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin 1 → Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualConnectionCoverContinuousTensor S hS s u z.val v =
      (S.atlas.charts s).fiberIsometry z
        (actualRegularConnection S hS u (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply actualContinuousCoverTensor_eq_regularPullback S hS s
    (canonicalBackground S hS u) (actualRegularConnection S hS u)
  · filter_upwards [actualRegularConnection_ae S hS u] with q hq
    exact hq.symm
  · exact actualConnectionCoverContinuousTensor_continuousOn S hS s u
  · intro P hP hsub
    change actualConnectionCoverContinuousTensor S hS s u =ᵐ[volume.restrict P]
      canonicalCoverTensor S hS s 1 (S.order - 1) u 0
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (actualConnectionCoverContinuousTensor_ae S hS s u)] with y hy
    exact hy.symm
  · exact actualRegularConnection_model_continuousOn S hS u

#print axioms actualConnectionCover_eq_regularPullback
end KnotHolonomy.ContractRevision20261029.ActualRegularConnectionNormalPullback
end
