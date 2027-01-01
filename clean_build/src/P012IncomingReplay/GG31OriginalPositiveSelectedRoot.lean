/- P012 replay: the same explicit delta/L are retained; source imports use only current hash-locked parents. -/
import P012IncomingReplay.GG31CurrentOriginalRetainedDeckAt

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
local instance p012_GG31OriginalPositiveSelectedRoot_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31OriginalPositiveSelectedRoot_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31OriginalPositiveSelectedRoot_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31OriginalPositiveSelectedRoot_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31OriginalPositiveSelectedRoot_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31OriginalPositiveSelectedRoot_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParameters x d

open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
local notation "Iu" => (𝓘(ℝ,Model 4))
set_option synthInstance.maxHeartbeats 85000
variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
variable (s : Completion.Surface d.disk)
local notation "Csel" => S.atlas.charts s

open SourceActualTwoCapEndFrameDeck SourceActualIncomingNativeDeckIsotropy001


/-- Literal original +1 rotation in complex coordinates; no sign or inverse
change between the registered radius-lift multiplier and the atlas generator. -/
theorem gg31Original_positiveCircle_eq_deckRoot (n : ℕ) :
    ((deckCircle n 1 : Circle) : ℂ) = SourceFiniteFourier.deckRoot n := by
  rw [deckCircle,Circle.coe_exp,SourceFiniteFourier.deckRoot]
  congr 1
  push_cast
  ring

/-- The actual native metric lift and actual regular cap gauge rotate by the
same original deck circle on the genuine physical ball, for every signed k. -/
theorem gg31Original_incomingMetricDeck_eq_regularRotation (n : ℕ) (k : ℤ)
    (Q : incomingComplementOpen) :
    incomingMetricDeck n k Q.val = (actualIncomingNativeCapRotation (deckCircle n k) Q).val := by
  apply Subtype.ext
  rfl

/-- Literal same D5-selected positive lift (not a root or chart reselected after
the frame proof) agrees with the original regular gauge cap action. -/
theorem originalGG07SignedIncoming_selectedRegularLift_positive
    (hn : 0 < n) (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n))
    (hD : Incoming829DeckData x d n hn L)
    (q : axisBox a₀ δ) (hq : (L q).val.2 ≠ 0) :
    ∃ hpos : (L (full779_positive n q)).val.2 ≠ 0,
      incoming773RegularLift x d n (L (full779_positive n q)) hpos =
        actualIncomingNativeCapRotation (deckCircle n 1) (incoming773RegularLift x d n (L q) hq) := by
  let Q := incoming773RegularLift x d n (L q) hq
  let Q' := actualIncomingNativeCapRotation (deckCircle n 1) Q
  have hB : incoming773LiftPoint x d n (L (full779_positive n q)) = incomingMetricDeck n 1 Q.val := by
    change incoming773LiftPoint x d n (L (full779_positive n q)) =
      incomingMetricDeck n 1 (incoming773LiftPoint x d n (L q))
    simpa only [Function.iterate_one] using hD.2.1 q 1
  have hLift : incoming773LiftPoint x d n (L (full779_positive n q)) = Q'.val :=
    hB.trans (gg31Original_incomingMetricDeck_eq_regularRotation n 1 Q)
  have hpos : (L (full779_positive n q)).val.2 ≠ 0 := by
    intro hz
    have hNorm : incomingNormalCoordinate (incoming773LiftPoint x d n (L (full779_positive n q))).val = 0 := by
      rw [incoming773LiftPoint_normal,hz,map_zero]
    have hAx : incoming773LiftPoint x d n (L (full779_positive n q)) ∈ incomingCapDivisor :=
      (incomingNormalCoordinate_zero_iff _).mp hNorm
    exact Q'.property (hLift ▸ hAx)
  exact ⟨hpos,Subtype.ext hLift⟩


/-- Real original chart point and incoming physical-end membership from the
literally same supported selected seam. No choice of a new end or chart. -/
theorem originalGG07SignedIncoming_actualOffAxis_endFromSameSeam
    (w : IncomingNativeFilledSeam x d n) (p : Model 4)
    (hSup : p ∈ uniformizingSource S.completion n (Csel).chart)
    (hReg : w.val.2 ≠ 0)
    (hPost : originalCollarAmbient x d S.completion false w.val.1 =
      uniformizingMap S.completion n (Csel).chart p) :
    ∃ z : ActualOriginalOffAxis S.bundle Csel, z.val = p ∧
      (coverPoint n (Csel).chart z).val ∈ actualEndOpen S.completion false := by
  let b := w.val.1
  have hp : (incomingAttachmentOriginalPoint x d S.completion b).val =
      uniformizingMap S.completion n (Csel).chart p := hPost
  have hOff : p ∈ OffAxisSource (G:=S.completion) n (Csel).chart := by
    refine ⟨hSup,?_⟩
    intro hBad
    have hOn : (incomingAttachmentOriginalPoint x d S.completion b).val ∈
        range (Completion.surfaceMap d.disk) := hp.symm ▸ hBad
    have hDiv := (actualIncomingAttachment_divisor_iff x d S.completion b).mpr hOn
    let r := incoming773RegularLift x d n w hReg
    have eqProj : (actualIncomingNativeCapProjection n r).val = incomingAttachmentCapPoint x d b :=
      incoming773RegularLift_projection x d n w hReg
    exact (actualIncomingNativeCapProjection n r).property (eqProj.symm ▸ hDiv)
  let z : ActualOriginalOffAxis S.bundle Csel := ⟨p,hOff⟩
  refine ⟨z,rfl,?_⟩
  change uniformizingMap S.completion n (Csel).chart p ∈ actualEndOpen S.completion false
  rw [← hp]
  exact ⟨(b.1,capAttachmentShift x d b.2),rfl⟩

#print axioms gg31Original_positiveCircle_eq_deckRoot
#print axioms gg31Original_incomingMetricDeck_eq_regularRotation
#print axioms originalGG07SignedIncoming_selectedRegularLift_positive
#print axioms originalGG07SignedIncoming_actualOffAxis_endFromSameSeam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
