import IncomingReduction036
import AnchorCharts036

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

theorem incoming_anchor (q : incomingCapBall) :
    ∃ e : lift0, ∀ u : Axis2, axisBase u ∈ (Incoming809.incoming949Chart x d n S hn q).domain →
      anchored n (Incoming809.incoming949Chart x d n S hn q).projection u e := by
  obtain ⟨T,hT,hA⟩ := incoming_cone_reduction n
  let L := T.toDiffeomorph.toPartialDiffeomorph
  let D := GP031046.incomingPieceDiffeomorph x d S.completion (gp)
  obtain ⟨E,hE⟩ := compose_patch incomingCapBall q _ D L
  let j := openInclusionPartialDiffeomorph I₄ incomingCapBall q
  have hv (z : Plane) (hz : z ∈ (incoming863InverseChart q).source) : z ∈ incomingCapBall := by
    have he : (incoming863InverseChart q z).val = z := j.toPartialEquiv.right_inv hz
    exact he ▸ (incoming863InverseChart q z).property
  have hR (z : Plane) (hz : z ∈ (incoming863InverseChart q).source) :
      (incoming863InverseChart q z).val = z :=
    j.toPartialEquiv.right_inv hz
  refine ⟨E,?_⟩
  intro u hu
  have hv₀ : L (axisBase u) ∈ incomingCapBall := by
    change T (axisBase u) ∈ incomingCapBall
    rw [hA]
    exact hv _ hu
  refine ⟨(hE _ (Set.mem_univ _) hv₀).1,?_⟩
  filter_upwards [(incoming863InverseChart q).open_source.mem_nhds hu] with z hz
  let v := incomingNativeBallMap n (incoming863InverseChart q z)
  have hv₁ : L (coneModel n z) = v.val := by
    change T (coneModel n z) = incomingNativeCover n (incoming863InverseChart q z).val
    rw [hR z hz,hT]
  have h₂ : L (coneModel n z) ∈ incomingCapBall := hv₁.symm ▸ v.property
  have he := (hE _ (Set.mem_univ _) h₂).2
  have hc : (⟨L (coneModel n z),h₂⟩ : incomingCapBall) = v := Subtype.ext hv₁
  rw [he,hc]
  rfl
#print axioms incoming_anchor
end Knot036.Chart
end
