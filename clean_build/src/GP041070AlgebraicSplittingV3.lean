import GP041070ActualNormalFiber
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041070
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer
def normalOrthogonalLift (y : OriginalSigma x d S.completion) :
    physicalNormalFiber x d n S y →ₗ[ℝ] V4 :=
  ((actualTangentPlane x d n S y)ᗮ).subtype.comp
    (actualTangentPlane x d n S y).quotientEquivOrthogonal.toLinearEquiv.toLinearMap

theorem normalOrthogonalLift_section (y : OriginalSigma x d S.completion)
    (w : physicalNormalFiber x d n S y) :
    physicalNormalProjection x d n S y (normalOrthogonalLift x d n S y w) = w := by
  let T := actualTangentPlane x d n S y
  let v := T.quotientEquivOrthogonal w
  change Submodule.Quotient.mk v.val = w
  rw [← Submodule.quotientEquivOrthogonal_symm_eq_mk T v.val v.property]
  exact T.quotientEquivOrthogonal.symm_apply_apply w

def tangentNormalSplitting (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion) :
    (V2 × physicalNormalFiber x d n S y) ≃ₗ[ℝ] V4 :=
  ((actualTangentPlaneEquiv x d n S hn D7 P y).prodCongr
    (actualTangentPlane x d n S y).quotientEquivOrthogonal.toLinearEquiv).trans
    ((actualTangentPlane x d n S y).prodEquivOfIsCompl _
      (actualTangentPlane x d n S y).isCompl_orthogonal)

theorem tangentNormalSplitting_apply (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) (v : V2) (w : physicalNormalFiber x d n S y) :
    tangentNormalSplitting x d n S hn D7 P y (v,w) =
      (show V4 from mfderiv I2 I4 (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y v) +
        normalOrthogonalLift x d n S y w := rfl

theorem normalProjection_splitting (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) (v : V2) (w : physicalNormalFiber x d n S y) :
    physicalNormalProjection x d n S y (tangentNormalSplitting x d n S hn D7 P y (v,w)) = w := by
  rw [tangentNormalSplitting_apply,map_add,normalOrthogonalLift_section]
  have ht : (mfderiv I2 I4
      (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y v) ∈
      (physicalNormalProjection x d n S y).ker := by
    rw [(physicalNormal_exact x d n S y).1]
    exact ⟨v,rfl⟩
  exact (congrArg (fun z : physicalNormalFiber x d n S y => z+w)
    (LinearMap.mem_ker.mp ht)).trans (zero_add w)
#print axioms normalOrthogonalLift_section
#print axioms tangentNormalSplitting_apply
#print axioms normalProjection_splitting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041070
