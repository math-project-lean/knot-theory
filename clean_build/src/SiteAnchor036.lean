import RetainedAnchor036
import OutgoingAnchor036
import IncomingAnchor036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)

open SourceActualTwoCapGluing001 SourceActualCapAttachment SourceOpenCollarGluing
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02.OriginalWeight809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OutgoingFields809
open SourceActualCapInteriorMembership SourceCapFilledTubeDiffeomorph SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Y₀" => normalized809Family x d n S hn
local notation "gp" => GP031044Record.buildGP01 x d S.completion
local notation "lift0" => PartialDiffeomorph I₄ I₄ Plane (X₀) ∞
local instance : TopologicalSpace (X₀) := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S

theorem site_anchor (β : ℝ) (k : Normalized809Index x d n S) :
    let C := (Y₀) β k
    ∃ e : lift0, ∀ u : Axis2, axisBase u ∈ C.domain → C.order ≠ 1 → anchored n C.projection u e := by
  have h₀ : Nonempty (lift0) := by
    have hv : (0 : Plane) ∈ incomingCapBall := by
      change (0 : Plane) ∈ Metric.ball 0 1
      simp
    obtain ⟨e,_⟩ := incoming_anchor x d n hn S ⟨0,hv⟩
    exact ⟨e⟩
  rcases k with ⟨a|p,h⟩ | (q | (⟨p,a⟩ | r))
  · exact ⟨h₀.some,fun _ _ he => False.elim (he rfl)⟩
  · obtain ⟨e,he⟩ := outgoing_anchor x d n hn S p h
    exact ⟨e,fun u hu _ => he u hu⟩
  · obtain ⟨e,he⟩ := incoming_anchor x d n hn S q
    exact ⟨e,fun u hu _ => he u hu⟩
  · obtain ⟨e,he⟩ := retained_anchor x d n hn S β p a
    exact ⟨e,fun u hu _ => he u hu⟩
  · exact ⟨h₀.some,fun _ _ he => False.elim (he rfl)⟩
#print axioms site_anchor
end Knot036.Chart
end
