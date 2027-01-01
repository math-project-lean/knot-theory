import GP031059OutgoingBoundaryTangentFrame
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
theorem trueBoundaryWrittenNormalZero (θ : Circle) (e : OpenPartialHomeomorph (sourceCapSurface x).core.carrier HalfPlane) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hs : B θ ∈ e.source) : (boundaryWrittenTangent e B θ).ofLp 0=0 := by
  let f : ℝ→Plane := fun t=>(e.extend boundaryModel) (B (θ * Circle.exp t))
  have hb : boundaryModel.IsBoundaryPoint (B θ) := by
    change B θ∈boundaryModel.boundary _
    rw [← (sourceCapSurface x).boundary.wholeBoundary]; exact Set.mem_range_self θ
  have z0 : (f 0).ofLp 0=0 := by
    simpa [f] using (maximalChart_boundary_iff e ((sourceCapSurface x).core.orientation.smooth ‹_›) hs).mp hb
  have pos (t : ℝ) : 0≤(f t).ofLp 0 := by
    exact (e (B (θ * Circle.exp t))).property
  have lm : IsLocalMin (normalCoordinate ∘ f) 0 := by
    apply Filter.Eventually.of_forall
    intro t; change (f 0).ofLp 0 ≤ (f t).ofLp 0; rw [z0]; exact pos t
  by_cases hf : DifferentiableAt ℝ f 0
  · have heq := ((normalCoordinate.hasFDerivAt.comp 0 hf.hasFDerivAt).fderiv.symm.trans lm.fderiv_eq_zero)
    exact congrArg (fun L : ℝ→L[ℝ] ℝ=>L 1) heq
  · change ((fderiv ℝ f 0) 1).ofLp 0=0
    rw [fderiv_zero_of_not_differentiableAt hf]; rfl

def writtenTimeAngleFrame (v w : Plane) : Plane→L[ℝ]Plane :=
  (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0).smulRight v + (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1).smulRight w
private theorem frameDet (v w : Plane) :
    LinearMap.det (writtenTimeAngleFrame v w).toLinearMap = v.ofLp 0*w.ofLp 1-w.ofLp 0*v.ofLp 1 := by
  rw [det_eq_coordinate_formula]; simp [writtenTimeAngleFrame,PiLp.proj_apply,normalVector_apply_zero,
    normalVector_apply_one,tangentVector_apply_zero,tangentVector_apply_one]
theorem trueBoundaryInwardAngularSign (θ : Circle) (e : OpenPartialHomeomorph (sourceCapSurface x).core.carrier HalfPlane) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hs : B θ ∈ e.source) (v : Plane) (hv : 0 < v.ofLp 0) :
    LinearMap.det (writtenTimeAngleFrame v (boundaryWrittenTangent e B θ)).toLinearMap < 0 := by
  have hp := (sourceCapSurface x).boundary.outwardFirst θ e ‹_› hs
  change 0 < LinearMap.det (writtenTimeAngleFrame (-normalVector) (boundaryWrittenTangent e B θ)).toLinearMap at hp
  rw [frameDet,trueBoundaryWrittenNormalZero x θ e ‹_› hs] at hp ⊢
  simp only [PiLp.neg_apply,normalVector_apply_zero,neg_mul,one_mul,zero_mul,sub_zero] at hp ⊢
  exact mul_neg_of_pos_of_neg hv (by linarith)
#print axioms trueBoundaryInwardAngularSign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
