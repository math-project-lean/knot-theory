import GP031051RetainedRecognition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

open SourceActualCapNormalCharts SourceActualCapRelativeNormalMap SourceActualCapInteriorLocalDiffeomorph
open Filter
open scoped Topology
theorem originalOutgoingSmoothInverseGerm (p : outgoingParameterOpen x d) :
    ∃ R : V4 → (sourceCapSurface x).core.carrier,
      ContMDiffAt 𝓘(ℝ,V4) boundaryModel ∞ R ((sourceCap x d).map p.val) ∧
      ∀ᶠ q : (sourceCapSurface x).core.carrier in 𝓝 p.val, R ((sourceCap x d).map q) = q := by
  have H := capRelativeNormalMap_interior_isLocalDiffeomorphAt x d p.val (outgoingParameter_interior x d p)
  let e := H.choose
  let u := ((p.val,(0 : ℝ×ℝ)) : ((sourceCapSurface x).core.carrier × (ℝ×ℝ)))
  have hin : u ∈ e.source := H.choose_spec.1
  have axes (q : (sourceCapSurface x).core.carrier) (hq : (q,0) ∈ e.source) :
      (sourceCap x d).map q = e (q,0) := by
    have eq := H.choose_spec.2 hq
    change capRelativeNormalMap x d q 0 = e (q,0) at eq
    rwa [capRelativeNormalMap_axis] at eq
  have ht : (sourceCap x d).map p.val ∈ e.target := (axes p.val hin).symm ▸ e.map_source hin
  refine ⟨fun z => (e.symm z).1,((e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)).fst,?_⟩
  have ha : ContinuousAt (fun q : (sourceCapSurface x).core.carrier => (q,(0 : ℝ×ℝ))) p.val :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ha.preimage_mem_nhds (e.open_source.mem_nhds hin)] with q hq
  rw [axes q hq]
  exact congrArg Prod.fst (e.left_inv hq)
/-- Smooth recognition usable on a mixed collar chart: no smoothness of the lift h is assumed. -/
theorem outgoingSmoothRecognition {E Z T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T] (J : ModelWithCorners ℝ E T) [TopologicalSpace Z] [ChartedSpace T Z]
    (h : Z → outgoingParameterOpen x d) (z : Z) (hc : ContinuousAt h z)
    (hs : ContMDiffAt J 𝓘(ℝ,V4) ∞ (fun y => (sourceCap x d).map (h y).val) z) :
    ContMDiffAt J boundaryModel ∞ (fun y => (h y).val) z := by
  obtain ⟨R,hR,hEq⟩ := originalOutgoingSmoothInverseGerm x d (h z)
  apply (hR.comp z hs).congr_of_eventuallyEq
  have cv : ContinuousAt (fun y => (h y).val) z := continuous_subtype_val.continuousAt.comp hc
  exact (cv.tendsto.eventually hEq).mono (fun y e => e.symm)
#print axioms originalOutgoingSmoothInverseGerm
#print axioms outgoingSmoothRecognition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
