import GP031060ActualAxisFixV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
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

open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart

def retainedAxisDomain : TopologicalSpace.Opens V2 :=
  ⟨physicalPlaneIn ⁻¹' (C).chart.source ∩
    (fun z => (C).chart (physicalPlaneIn z)) ⁻¹' (capAttachmentOriginalPiece x d S.completion : Set _), by
    have hc : ContinuousOn (fun z : V2 => (C).chart (physicalPlaneIn z)) (physicalPlaneIn ⁻¹' (C).chart.source) :=
      (C).chart.continuousOn.comp physicalPlaneIn.continuous.continuousOn (fun _ hz => hz)
    exact hc.isOpen_inter_preimage ((C).chart.open_source.preimage physicalPlaneIn.continuous)
      (capAttachmentOriginalPiece x d S.completion).isOpen⟩

def retainedAxisToPiece (z : retainedAxisDomain x d n S p) : capAttachmentOriginalPiece x d S.completion :=
  ⟨(C).chart (physicalPlaneIn z.val), z.property.2⟩

theorem retainedAxisToPiece_smooth :
    letI := S.completion.ambientCharts
    ContMDiff I2 I4 ∞ (retainedAxisToPiece x d n S p) := by
  let := S.completion.ambientCharts; let := S.completion.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  change ContMDiff I2 I4 ∞ (fun z : retainedAxisDomain x d n S p => (C).chart (physicalPlaneIn z.val))
  intro z
  exact ((C).smooth.contMDiffAt ((C).chart.open_source.mem_nhds z.property.1)).comp z
    ((physicalPlaneIn.contMDiff.comp contMDiff_subtype_val) z)

def retainedAxisToNativeDomain (z : retainedAxisDomain x d n S p) : retained949Domain x d n S p :=
  ⟨physicalPlaneIn z.val, by
    change normalUniformizingCoordinates n (physicalPlaneIn z.val) ∈ (C).chart.source ∧
      (C).chart (normalUniformizingCoordinates n (physicalPlaneIn z.val)) ∈ (capAttachmentOriginalPiece x d S.completion : Set _)
    rw [retained_uniformizing_fixes_plane]
    exact z.property⟩

theorem retained_axis_point_readback (z : retainedAxisDomain x d n S p) :
    retained949Map x d n S p (retainedAxisToNativeDomain x d n S p z) =
      rightInclusion (actualTwoCapOverlap x d S.completion) (retainedAxisToPiece x d n S p z) := by
  apply congrArg (rightInclusion (actualTwoCapOverlap x d S.completion))
  apply Subtype.ext
  exact congrArg (C).chart (retained_uniformizing_fixes_plane n z.val)

theorem retained_axis_smooth_tangent :
    letI := actualPieceChartedSpace x d S.completion
    let F := fun z : retainedAxisDomain x d n S p => retained949Map x d n S p (retainedAxisToNativeDomain x d n S p z)
    let K := fun z : retainedAxisDomain x d n S p => rightInclusion (actualTwoCapOverlap x d S.completion) (retainedAxisToPiece x d n S p z)
    ContMDiff I2 I4 ∞ F ∧ ∀z, mfderiv I2 I4 F z = mfderiv I2 I4 K z := by
  let := actualPieceChartedSpace x d S.completion
  let := S.completion.ambientCharts; let := S.completion.ambientManifold
  have he := funext (retained_axis_point_readback x d n S p)
  dsimp only
  rw [he]
  have hr : ContMDiff I4 I4 ∞ (rightInclusion (actualTwoCapOverlap x d S.completion)) :=
    contMDiff_subtype_val.comp (originalPieceDiffeomorph x d S.completion (actual_same_completion x d n S)).contMDiff
  exact ⟨hr.comp (retainedAxisToPiece_smooth x d n S p), fun _ => rfl⟩
#print axioms retained_axis_point_readback
#print axioms retained_axis_smooth_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
