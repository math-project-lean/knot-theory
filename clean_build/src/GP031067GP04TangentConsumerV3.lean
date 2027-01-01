import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031067Consumer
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

/-- The actual tangent plane, for the normal-quotient input of GP04. -/
def actualTangentPlane (y : OriginalSigma x d S.completion) : Submodule ℝ V4 :=
  LinearMap.range (mfderiv I2 I4
    (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y).toLinearMap

/-- The GP03 field constructs an equivalence onto the actual tangent image, not an arbitrary plane. -/
def actualTangentPlaneEquiv (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion) :
    V2 ≃ₗ[ℝ] actualTangentPlane x d n S y :=
  LinearEquiv.ofInjective (mfderiv I2 I4
    (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y).toLinearMap
    (P.closedSurface.2.2.2.2.1 y)

theorem actualTangentPlaneEquiv_readback (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) (v : V2) :
    (actualTangentPlaneEquiv x d n S hn D7 P y v).val =
      mfderiv I2 I4 (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y v := rfl

theorem actualTangentPlane_rank_two (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion) :
    Module.finrank ℝ (actualTangentPlane x d n S y) = 2 := by
  rw [← (actualTangentPlaneEquiv x d n S hn D7 P y).finrank_eq]
  simp

/- Concrete GP04-facing use of the genuine supplier on the very same D7. -/
include hn D7 in
theorem actual_supplier_tangent_rank (y : OriginalSigma x d S.completion) :
    Module.finrank ℝ (actualTangentPlane x d n S y) = 2 :=
  actualTangentPlane_rank_two x d n S hn D7 (GP03.actual x d n S hn D7) y
theorem actual_surface_topology : T2Space (OriginalSigma x d S.completion) ∧
    SecondCountableTopology (OriginalSigma x d S.completion) :=
  ⟨GP031054.originalSigmaHausdorff x d S.completion,
   GP031054.originalSigmaSecondCountable x d S.completion⟩
#print axioms actual_surface_topology
#print axioms actualTangentPlaneEquiv
#print axioms actualTangentPlaneEquiv_readback
#print axioms actualTangentPlane_rank_two
#print axioms actual_supplier_tangent_rank
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031067Consumer
