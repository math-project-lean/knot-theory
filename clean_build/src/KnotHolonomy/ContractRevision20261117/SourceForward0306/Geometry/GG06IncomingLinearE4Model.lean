import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingChartRestriction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalQuotientAtlas
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ) (hn : 0<n)
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirections)
def incomingNativeLinearCoordinates : (unknotPlane × E2) ≃L[ℝ] E4 := by
  let j : (unknotPlane × E2) →ₗ[ℝ] E4 :=
    (unknotPlane.subtype.comp (LinearMap.fst ℝ unknotPlane E2)) +
      (normalDirections unknotRepresentative 1).toLinearMap.comp (LinearMap.snd ℝ unknotPlane E2)
  let l : (unknotPlane × E2) ≃ₗ[ℝ] E4 :=
    { j with
      invFun := fun z => (unkTang z,unknotNormalReadout z)
      left_inv := by
        intro t; apply Prod.ext
        · apply Subtype.ext
          change unkJoin t - normalDirections _ _ (unknotNormalReadout (unkJoin t)) = _
          rw [unkJoin_normal]; exact add_sub_cancel_right _ _
        · exact unkJoin_normal t
      right_inv := by
        intro z
        change z-normalDirections _ _ (unknotNormalReadout z)+normalDirections _ _ (unknotNormalReadout z) = z
        exact sub_add_cancel _ _ }
  exact l.toContinuousLinearEquiv
theorem incomingNativeLinearCoordinates_val (t : unknotPlane × E2) :
    incomingNativeLinearCoordinates t = unkJoin t := rfl
#print axioms incomingNativeLinearCoordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
