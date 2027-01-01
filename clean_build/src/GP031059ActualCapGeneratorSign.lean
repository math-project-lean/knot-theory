import GP031059ActualBoundaryInwardFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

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
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.ContractRevision20261109.SourceRawComplementGeometry
open Filter
open scoped Topology
set_option quotPrecheck false
local notation "S" => sourceCapSurface x
local notation "B" => (sourceCapSurface x).boundary.map
open SourceActualCapNormalCharts SourceActualCapTangentDynamics
/-- Express the actual cap flow generator in an original positive Seifert chart.
The adapted chart is only assumed maximal, not positive. -/
def trueCapTimeColumn (θ : Circle)
    (e : OpenPartialHomeomorph (sourceCapSurface x).core.carrier HalfPlane) : Plane :=
  let p := B θ
  let c := capSurfaceChart x d p
  let y := (c.extend boundaryModel) p
  transitionDerivative c e y (capChartField x d p (y,0)).1

theorem trueCapGeneratorBoundarySign (θ : Circle)
    (e : OpenPartialHomeomorph (sourceCapSurface x).core.carrier HalfPlane)
    (he : e∈(sourceCapSurface x).core.orientation.charts) (hs : B θ∈e.source) :
    LinearMap.det (writtenTimeAngleFrame (trueCapTimeColumn x d θ e)
      (boundaryWrittenTangent e B θ)).toLinearMap < 0 := by
  apply trueBoundaryInwardAngularSign x θ e he hs
  let p := B θ
  let c := capSurfaceChart x d p
  let y := (c.extend boundaryModel) p
  have hb : boundaryModel.IsBoundaryPoint p := by
    change p∈boundaryModel.boundary _
    rw [←(sourceCapSurface x).boundary.wholeBoundary]; exact Set.mem_range_self θ
  have hc : p∈c.source := by dsimp [c]; exact?
  obtain ⟨hn,ht,_⟩ := transition_at_boundary_point c e (capSurfaceChart_maximal x d p)
    ((sourceCapSurface x).core.orientation.smooth he) hc hs hb
  change 0 < ((transitionDerivative c e y) (capChartField x d p (y,0)).1).ofLp 0
  rw [linearMap_normal_coordinates,ht,mul_zero,add_zero]
  exact mul_pos (capChartField_boundary_inward x d p hb) hn

#print axioms trueCapGeneratorBoundarySign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
