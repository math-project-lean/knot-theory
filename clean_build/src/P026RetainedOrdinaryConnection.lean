import P026RetainedOrdinaryDifferential
import P026OrdinaryRetainedConnection
import P026MixedOperatorCalculus
import P026FoundationGG30

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026RetainedOrdinaryConnection
open P026Ordinary P026GG28RetainedOrdinary P026GG28RetainedOrdinary.FixedArrow
open P026RetainedOrdinaryDifferential P026Connection
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {a : retained949Domain x d n S p} {q : capAttachmentOriginalPiece x d S.completion}
  {b : (retained949RegularChart x d n S q).domain}

theorem ordinary_coefficients_pullback (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (hu : u ∈ A.base.source) (v : E4) (T : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualOrdinaryCoefficients x d S β q b ⟨A.base u,A.target (A.base.map_source hu)⟩
      (fderiv ℝ A.base u v) T =
    actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
      (coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu))
      (coverTangent n (S.atlas.charts p).chart (A.sourcePoint u hu) (A.sourceGauge.symm v)) T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  change actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
    (ordinaryPoint x d S q b (A.base u))
    (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q b) (A.base u)
      (fderiv ℝ A.base u v)) T = _
  rw [true_point_derivative A u hu v, ← A.point_eq u hu]

theorem forward_coefficients (hS : S.GeometryConditions)
    (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (hu : u ∈ A.base.source) (v : E4) (T : AdjointModel) :
    fderiv ℝ (fun w => (A.transition w).symm T) u v +
      retained809Coefficients x d S hS p a u v ((A.transition u).symm T) =
    (A.transition u).symm
      (actualOrdinaryCoefficients x d S β q b ⟨A.base u,A.target (A.base.map_source hu)⟩
        (fderiv ℝ A.base u v) T) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let z := A.sourcePoint u hu
  have hF := ((actualRetainedFrame_smooth S.bundle (S.atlas.charts p) S.adjoint) z.val z.property).contDiffAt
    ((S.atlas.charts p).offAxis_open.mem_nhds z.property)
  have hcol := (hF.differentiableAt (by simp)).clm_apply (differentiableAt_const T)
  have hd := (hcol.hasFDerivAt.comp u A.sourceGauge.symm.hasFDerivAt).fderiv
  have hc := actualRetainedFrame_coefficients S.bundle S.adjoint S.reference S.nativeAdjoint
    (S.atlas.charts p) (referenceCoverCoefficients S hS p)
    (referenceCoverCoefficients_condition S hS p) z (A.sourceGauge.symm v) T
  rw [ordinary_coefficients_pullback A u hu v T, retained809Coefficients_readback]
  change fderiv ℝ (fun w => actualRetainedFrame S.bundle (S.atlas.charts p)
    (A.sourceGauge.symm w) T) u v +
      referenceCoverCoefficients S hS p z.val (A.sourceGauge.symm v)
        (actualRetainedFrame S.bundle (S.atlas.charts p) z.val T) = _
  rw [show fderiv ℝ (fun w => actualRetainedFrame S.bundle (S.atlas.charts p)
      (A.sourceGauge.symm w) T) u v =
      fderiv ℝ (fun w => actualRetainedFrame S.bundle (S.atlas.charts p) w T)
        z.val (A.sourceGauge.symm v) from
    congrArg (fun L : E4 →L[ℝ] AdjointModel => L v) hd]
  exact hc

theorem coefficients_transition (hS : S.GeometryConditions)
    (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (hu : u ∈ A.base.source) (v : E4) (T : AdjointModel) :
    actualOrdinaryCoefficients x d S β q b ⟨A.base u,A.target (A.base.map_source hu)⟩
      (fderiv ℝ A.base u v) (A.transition u T) =
    A.transition u (retained809Coefficients x d S hS p a u v T) -
      fderiv ℝ (fun w => (A.transition w).toContinuousLinearEquiv.toContinuousLinearMap) u v T := by
  apply P026MixedOperatorCalculus.inverse_connection_sub A.base.open_source u hu
    (fun w => (A.transition w).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun w => (A.transition w).toContinuousLinearEquiv.toContinuousLinearMap)
    ((A.transition_inverse_smooth u hu).contDiffAt (A.base.open_source.mem_nhds hu) |>.differentiableAt (by simp))
    ((A.transition_smooth u hu).contDiffAt (A.base.open_source.mem_nhds hu) |>.differentiableAt (by simp))
    (fun _ _ _ => LinearIsometryEquiv.apply_symm_apply _ _)
    (fun _ => LinearIsometryEquiv.symm_apply_apply _ _)
    (fun w => actualOrdinaryCoefficients x d S β q b
      ⟨A.base u,A.target (A.base.map_source hu)⟩ (fderiv ℝ A.base u w))
    (fun w => retained809Coefficients x d S hS p a u w)
  intro w t
  exact forward_coefficients hS A u hu w t

end P026RetainedOrdinaryConnection
end KnotHolonomy.ContractRevision20261117.SourceForward0306
