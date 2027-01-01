/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31IncomingSelectedAxisRoot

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
local instance p012_GG31IncomingSelectedMetricODEBox_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31IncomingSelectedMetricODEBox_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31IncomingSelectedMetricODEBox_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31IncomingSelectedMetricODEBox_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31IncomingSelectedMetricODEBox_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
open Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

local instance p012_GG31IncomingSelectedMetricODEBox_local_6 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31IncomingSelectedMetricODEBox_local_7 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace

variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (s : Completion.Surface d.disk)

-- The same retained smaller box, including actual on-axis q, supplies the
-- original positive-radius four-coordinate ODE and its isometric realization.
-- No flatness proof, all-directions claim or incompatible GG16ParallelFrame is imported.
theorem originalGG07IncomingSelected_metricODEBox
    (a₀ : axisPlane) (D : OriginalGG07IncomingNativeReadback x d n S s a₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n),
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
    ∀ q₀ : axisBox a₀ ρ,
      let z := originalBoxPos (full778_shrink hρ q₀)
      ∃ h : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart,
        let C := GG14Data.ofActual S hS s z h
        let F := actualLocalColourField S hS s z
        0 < C.clockRadius ∧ IsOpen (fixedNativeBox z C.clockRadius) ∧
        z ∈ fixedNativeBox z C.clockRadius ∧
        ContDiffOn ℝ ∞ F (fixedNativeBox z C.clockRadius) ∧
        (∀ t ∈ fixedNativeBox z C.clockRadius, ∃ T : AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
          ∀ A, T A = F t A) ∧
        ∀ a ∈ fixedClockBox C.clockRadius, ∀ (k : Fin 4) (Q : ActualModelEnd) (t : ℝ),
          t ∈ Ioo (-2*C.clockRadius) (2*C.clockRadius) →
          HasDerivAt (fun v => endpointWithInitialFrame S hS s k ((coordinateVertex z a k.val,v),Q))
            ((coordinateCoefficient S hS s k (coordinateVertex z a k.val,t)).comp
              (endpointWithInitialFrame S hS s k ((coordinateVertex z a k.val,t),Q))) t := by
  obtain ⟨δ,hδ,L,_,_,ρ,hρ,hρδ,hsupport,_⟩ := D
  refine ⟨δ,hδ,L,ρ,hρ,hρδ,?_⟩
  intro q₀
  let z := originalBoxPos (full778_shrink hρδ q₀)
  let h := hsupport q₀
  let C := GG14Data.ofActual S hS s z h
  refine ⟨h,C.clockRadius_pos,C.native_open,C.native_center,
    actualLocalColourField_smooth S hS s z h,?_,C.stage_ODE⟩
  intro t ht
  refine ⟨actualLocalColourFrame S hS s z h t ht,?_⟩
  intro A
  simp [actualLocalColourFrame_apply,z]

#print nativeFourCoordinateFrame
#print fourCoordinateFrame
#print coordinateVertex
#print coordinatePath
#print coordinateStepFactor
#print nativeClockHomeomorph
#print actualLocalColourField
#print coordinateCoefficient
#print fixedNativeBox
#print axioms originalGG07IncomingSelected_metricODEBox
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
