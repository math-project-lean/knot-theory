import GP031065OutgoingPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031065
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
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn) (i : Fin D7.charts.finite.size)
variable (p : CapSurface x) (hm : (Sum.inr p : CapFilledCarrier x d n) ∈ actual962FullPiece x d n)
set_option quotPrecheck false
local notation "ix" => (Sum.inl ⟨Sum.inr p,hm⟩ : Normalized809Index x d n S)
local notation "A" => normalized809Coordinate x d n S hn ix
variable (hi : D7.charts.finite.index i = .inl ⟨.inr p,hm⟩)
theorem same_D7_outgoing_axis_tangent :
    letI := actualPieceChartedSpace x d S.completion
    let F := fun z : sameD7PlaneDomain x d n S hn D7 i =>
      (D7.charts.chart i).projection (physicalPlaneIn z.val)
    let K := fun z : sameD7PlaneDomain x d n S hn D7 i =>
      (GP031049.pushedOutgoingToFull x d S.completion
        (outgoingAxisSurfaceParameter x d n hn p hm
          (sameD7OutgoingAxisParameter x d n S hn D7 i p hm hi z))).val
    ContMDiff I2 I4 ∞ F ∧ ∀z, mfderiv I2 I4 F z = mfderiv I2 I4 K z := by
  let := actualPieceChartedSpace x d S.completion
  have he := funext (same_D7_outgoing_axis_point x d n S hn D7 i p hm hi)
  dsimp only
  rw [he]
  have hs := (outgoing_axis_projection_tangent x d n S hn p hm).1
  have eq := funext (outgoingAxis_projection_point x d n S hn p hm)
  rw [eq] at hs
  exact ⟨hs.comp (sameD7OutgoingAxisParameter_smooth x d n S hn D7 i p hm hi),fun _=>rfl⟩
#print axioms same_D7_outgoing_axis_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031065
