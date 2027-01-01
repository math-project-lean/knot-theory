/- P012 replay: the same explicit delta/L are retained; source imports use only current hash-locked parents. -/
import P012IncomingReplay.GG31OriginalPositiveSelectedRoot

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
local instance p012_GG31OriginalPositiveSelectedPosition_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31OriginalPositiveSelectedPosition_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31OriginalPositiveSelectedPosition_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31OriginalPositiveSelectedPosition_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31OriginalPositiveSelectedPosition_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31OriginalPositiveSelectedPosition_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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



open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Exact common real-to-complex basis [1,i] in both original native normal
rotations. No normal-axis reflection, inverse, or different lift. -/
theorem gg31ActualNativeNormalRotation_eq_cover (c : Circle) (v : Model 2) :
    nativeNormalRotation (c : ℂ) v = CompatibleCover.normalRotation c v := by
  have hC : normalComplexCLM v = Complex.orthonormalBasisOneI.repr.symm v := rfl
  unfold nativeNormalRotation CompatibleCover.normalRotation
  change Complex.orthonormalBasisOneI.repr ((c : ℂ) * normalComplexCLM v) =
    Complex.orthonormalBasisOneI.repr ((c : ℂ) * Complex.orthonormalBasisOneI.repr.symm v)
  rw [hC]

private theorem gg31AxisBoxJoin_projections (z : axisPlane) (w : Model 2) :
    tangentialProjection (z.val + normalInclusion w) = z.val ∧
    normalProjection (z.val + normalInclusion w) = w := by
  have hn : normalProjection z.val = 0 := z.property
  have hz2 : z.val (2 : Fin 4) = 0 := by
    rw [← (gg31NativeNormalCoords z.val).1,hn]; rfl
  have hz3 : z.val (3 : Fin 4) = 0 := by
    rw [← (gg31NativeNormalCoords z.val).2,hn]; rfl
  constructor
  · ext i
    fin_cases i <;> simp [tangentialProjection,normalInclusion,
      ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,
      EuclideanSpace.inner_single_left,hz2,hz3]
  · ext i
    fin_cases i
    · change (normalProjection (z.val + normalInclusion w)) (0 : Fin 2) = w 0
      rw [(gg31NativeNormalCoords (z.val + normalInclusion w)).1]
      simp [normalInclusion,ContinuousLinearMap.smulRight_apply,PiLp.add_apply,
        PiLp.smul_apply,EuclideanSpace.inner_single_left,hz2]
    · change (normalProjection (z.val + normalInclusion w)) (1 : Fin 2) = w 1
      rw [(gg31NativeNormalCoords (z.val + normalInclusion w)).2]
      simp [normalInclusion,ContinuousLinearMap.smulRight_apply,PiLp.add_apply,
        PiLp.smul_apply,EuclideanSpace.inner_single_left,hz3]

/-- Original selected full-box positive map is literally the +1 original atlas
deckCoordinates in the same retained chart, including on the axis. -/
theorem gg31OriginalBoxPos_fullPositive_deckCoordinates (n : ℕ) (a₀ : axisPlane) (δ : ℝ)
    (q : axisBox a₀ δ) :
    originalBoxPos (full779_positive n q) = deckCoordinates n 1 (originalBoxPos q) := by
  let t := q.1.val
  let w := q.2.val
  have hm : originalBoxPos q = t.val + normalInclusion w := rfl
  have hπ := gg31AxisBoxJoin_projections t w
  unfold deckCoordinates
  rw [hm,hπ.1,hπ.2]
  by_cases hz : q.2.val = 0
  · rw [full779_positive,dite_eq_left hz,hm]
    have h0 : w = 0 := hz
    simp [h0]
  · rw [full779_positive,dite_eq_right hz]
    change t.val + normalInclusion (nativeNormalRotation (SourceFiniteFourier.deckRoot n) w) =
      t.val + normalInclusion (CompatibleCover.normalRotation (deckCircle n 1) w)
    rw [← gg31Original_positiveCircle_eq_deckRoot n, gg31ActualNativeNormalRotation_eq_cover]

/-- Proof-only radius shrink preserves the literal original full-box positive
map. This is equality of the exact selected input root, not merely projection. -/
theorem gg31FullShrink_fullPositive_commute (n : ℕ) (a₀ : axisPlane)
    (ρ δ : ℝ) (h : ρ ≤ δ) (q : axisBox a₀ ρ) :
    full778_shrink h (full779_positive n q) = full779_positive n (full778_shrink h q) := by
  have hsame : (full778_shrink h q).2.val = q.2.val := rfl
  by_cases hz : q.2.val = 0
  · simp only [full779_positive,dite_eq_left hz,dite_eq_left (hsame.trans hz)]
  · have hh : (full778_shrink h q).2.val ≠ 0 := fun e => hz (hsame.symm.trans e)
    simp only [full779_positive,dite_eq_right hz,dite_eq_right hh]
    apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem gg31ActualDeckCoordinates_continuous (n : ℕ) (k : ℤ) :
    Continuous (deckCoordinates n k) := by
  unfold deckCoordinates
  exact tangentialProjection.continuous.add
    (normalInclusion.continuous.comp
      ((CompatibleCover.normalRotation (deckCircle n k)).continuous.comp normalProjection.continuous))

#print axioms gg31ActualNativeNormalRotation_eq_cover
#print axioms gg31OriginalBoxPos_fullPositive_deckCoordinates
#print axioms gg31FullShrink_fullPositive_commute
#print axioms gg31ActualDeckCoordinates_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
