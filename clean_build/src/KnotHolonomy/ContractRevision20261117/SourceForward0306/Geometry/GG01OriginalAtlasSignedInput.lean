import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualReciprocalGerms
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalDictionary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
include hS hPositive in
theorem actualPostedOutgoingNormal_positive (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d.disk) true z 0 ∈ (C).chart.target) :
    let N := endNormalTransitionInFrame S.completion C (originalEndTube (d:=d.disk)) true z
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    0 < (N (e 0)) 0*(N (e 1)) 1-(N (e 0)) 1*(N (e 1)) 0 :=
  originalOutgoingNormalTransition_positive S.completion C (actualAtlas_positiveNormalChart S hS hPositive p) z hz hp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPostedOutgoingNormal_positive
