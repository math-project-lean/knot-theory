import GP031050Retained
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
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
/-- Literal ordinary plane charts cut from the original pushed-in smooth Seifert surface.
The complete domain of each chart is inside the outgoing physical attachment. -/
theorem outgoingPlaneChart (p : outgoingParameterOpen x d) :
    ∃ c : PartialDiffeomorph boundaryModel IP ((sourceCapSurface x).core.carrier) Plane ∞, p.val ∈ c.source ∧ c.source ⊆ (outgoingParameterOpen x d : Set ((sourceCapSurface x).core.carrier)) := by
  let e := extChartAt boundaryModel p.val
  let U := outgoingParameterOpen x d
  let V := interior e.target ∩ e.symm ⁻¹' (U : Set ((sourceCapSurface x).core.carrier))
  have hp : e p.val ∈ interior e.target := boundaryModel.isInteriorPoint_iff.mp (outgoingParameter_interior x d p)
  have src : p.val ∈ e.source := mem_extChartAt_source _
  have hi : ContMDiffOn IP boundaryModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm _
  have vopen : IsOpen V := (hi.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior U.isOpen
  let c : PartialDiffeomorph boundaryModel IP ((sourceCapSurface x).core.carrier) Plane ∞ := {
    toPartialEquiv := {
      toFun := e
      invFun := e.symm
      source := e.source ∩ e ⁻¹' V
      target := V
      map_source' := fun _ h => h.2
      map_target' := fun y hy => ⟨e.map_target (interior_subset hy.1),by change e (e.symm y) ∈ V; rwa [e.right_inv (interior_subset hy.1)]⟩
      left_inv' := fun _ h => e.left_inv h.1
      right_inv' := fun _ h => e.right_inv (interior_subset h.1) }
    open_source := (continuousOn_extChartAt (I:=boundaryModel) p.val).isOpen_inter_preimage (isOpen_extChartAt_source p.val) vopen
    open_target := vopen
    contMDiffOn_toFun := contMDiffOn_extChartAt.mono (fun _ h => by simpa only [e,extChartAt,OpenPartialHomeomorph.extend_source] using h.1)
    contMDiffOn_invFun := hi.mono (fun _ h => interior_subset h.1) }
  refine ⟨c,⟨src,hp,?_⟩,?_⟩
  · change e.symm (e p.val) ∈ U; rw [e.left_inv src]; exact p.property
  · intro q h; have hv : e.symm (e q) ∈ U := h.2.2
    rwa [e.left_inv h.1] at hv
#print axioms outgoingPlaneChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
