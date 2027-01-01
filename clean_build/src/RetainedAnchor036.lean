import P053RetainedScalarNormal
import AnchorCharts036
import ConeLinear036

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

open Geometry.GG02.Reentry984
theorem retained_anchor (β : ℝ) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p) :
    let C := retained809NormalizedChart x d n S hn β p a
    ∃ e : lift0, ∀ u : Axis2, axisBase u ∈ C.domain → anchored n C.projection u e := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := retained809NormalizedChart x d n S hn β p a
  let H := (S.atlas.charts p).chart
  let L : PartialDiffeomorph I₄ I₄ Plane (Completion.Ambient d.disk) ∞ :=
    { toPartialEquiv := H.chart.toPartialEquiv
      open_source := H.chart.open_source
      open_target := H.chart.open_target
      contMDiffOn_toFun := H.smooth
      contMDiffOn_invFun := H.smooth_inverse }
  let t := retained984Weight x d n S p a.val
  let F := (retained950NativeGauge t).symm
  let R := F.toDiffeomorph.toPartialDiffeomorph.trans L
  let U := capAttachmentOriginalPiece x d S.completion
  let y : U := ⟨uniformizingMap S.completion n H a.val,a.property.2⟩
  let D := GP031046.originalPieceDiffeomorph x d S.completion (gp)
  obtain ⟨E,hE⟩ := compose_patch U y _ D R
  have hMain (v : Plane) (hv : v ∈ C.domain) :
      coneModel n v ∈ E.source ∧ C.projection v = E (coneModel n v) := by
    have h₀ : F v ∈ retained949Domain x d n S p := hv.1
    have hq : F (coneModel n v) = normalUniformizingCoordinates n (F v) :=
      (cone_gauge n t v).symm
    have h₁ : coneModel n v ∈ R.source := by
      change coneModel n v ∈ univ ∧ F (coneModel n v) ∈ H.chart.source
      rw [hq]
      exact ⟨trivial,h₀.1⟩
    have hP : R (coneModel n v) = uniformizingMap S.completion n H (F v) :=
      congrArg H.chart hq
    have h₂ : R (coneModel n v) ∈ U := hP.symm ▸ h₀.2
    refine ⟨(hE _ h₁ h₂).1,?_⟩
    have hc : (⟨R (coneModel n v),h₂⟩ : U) =
        ⟨uniformizingMap S.completion n H (F v),h₀.2⟩ := Subtype.ext hP
    rw [(hE _ h₁ h₂).2,hc]
    change retained949Projection x d n S p a (F v) = _
    rw [retained949Projection,Registry809.native949Extend,dif_pos h₀]
    rfl
  refine ⟨E,?_⟩
  intro u hu
  have h₁ := (hMain (axisBase u) hu).1
  rw [cone_axis] at h₁
  exact ⟨h₁,(C.domain_open.eventually_mem hu).mono fun v hv => (hMain v hv).2⟩
#print axioms retained_anchor
end Knot036.Chart
end
