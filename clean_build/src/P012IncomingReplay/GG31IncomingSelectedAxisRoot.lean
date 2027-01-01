/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31IncomingSelectedRelativeFrame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012_GG31IncomingSelectedAxisRoot_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31IncomingSelectedAxisRoot_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31IncomingSelectedAxisRoot_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31IncomingSelectedAxisRoot_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31IncomingSelectedAxisRoot_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
open Geometry.GG13
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature


variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (s : Completion.Surface d.disk)
local notation "Csel" => S.atlas.charts s

/- On the literal current GG07 selected full-box datum, the recorded native
normal root detects the original retained puncture. The whole smaller box
lies in the actual strict tail, including its axis. -/
theorem originalGG07IncomingSelected_axisRoot
    (a₀ : axisPlane) (D : OriginalGG07IncomingNativeReadback x d n S s a₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n),
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
    ∀ q₀ : axisBox a₀ ρ,
      let q := full778_shrink hρ q₀
      let z := originalBoxPos q
      ((L q).val.2 ≠ 0 ↔ z ∈ OffAxisSource (G:=S.completion) n (Csel).chart) ∧
      z ∈ uniformizingSource S.completion n (Csel).chart ∧
      1 < actualAttachedTime d.disk (uniformizingMap S.completion n (Csel).chart z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨δ,hδ,L,_hop,post,ρ,hρ,hρδ,hsupport,_germs⟩ := D
  refine ⟨δ,hδ,L,ρ,hρ,hρδ,?_⟩
  intro q₀
  let q := full778_shrink hρδ q₀
  let z := originalBoxPos q
  let b := (L q).val.1
  have hpost : (incomingAttachmentOriginalPoint x d S.completion b).val =
      uniformizingMap S.completion n (Csel).chart z := post q
  have hTime : 1 < actualAttachedTime d.disk (uniformizingMap S.completion n (Csel).chart z) := by
    rw [← hpost]
    change 1 < actualAttachedTime d.disk (ASDGeometry.openEndMap (d:=d.disk) false
      (b.1,capAttachmentShift x d b.2))
    rw [actualAttachedTime_openEnd_all]
    change 1 < 2+b.2.val
    linarith [b.2.property.1]
  have hSupport : z ∈ uniformizingSource S.completion n (Csel).chart := hsupport q₀
  constructor
  · constructor
    · intro hr
      refine ⟨hSupport,?_⟩
      intro hBad
      have hPostOn : (incomingAttachmentOriginalPoint x d S.completion b).val ∈
          range (Completion.surfaceMap d.disk) := hpost.symm ▸ hBad
      have hd := (actualIncomingAttachment_divisor_iff x d S.completion b).mpr hPostOn
      let Q := incoming773RegularLift x d n (L q) hr
      have e : (actualIncomingNativeCapProjection n Q).val = incomingAttachmentCapPoint x d b :=
        incoming773RegularLift_projection x d n (L q) hr
      exact (actualIncomingNativeCapProjection n Q).property (e.symm ▸ hd)
    · intro hOff hzero
      let Q := incoming773LiftPoint x d n (L q)
      have hNorm : incomingNormalCoordinate Q.val = 0 := by
        rw [show Q = incoming773LiftPoint x d n (L q) from rfl,
          incoming773LiftPoint_normal,hzero,map_zero]
      have hDiv : Q ∈ incomingCapDivisor :=
        (incomingNormalCoordinate_zero_iff _).mp hNorm
      have hProjDiv : incomingNativeBallMap n Q ∈ incomingCapDivisor :=
        (incomingNativeBallMap_divisor_iff n Q).mpr hDiv
      have he : incomingNativeBallMap n Q = incomingAttachmentCapPoint x d b :=
        incoming773LiftPoint_projection x d n (L q)
      exact hOff.2 (hpost ▸ (actualIncomingAttachment_divisor_iff x d S.completion b).mp (he ▸ hProjDiv))
  · exact ⟨hSupport,hTime⟩

#print axioms originalGG07IncomingSelected_axisRoot
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
