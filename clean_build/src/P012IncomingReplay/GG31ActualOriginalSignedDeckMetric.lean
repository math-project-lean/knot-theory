/- P012 replay: the same explicit delta/L are retained; source imports use only current hash-locked parents. -/
import P012IncomingReplay.GG31OriginalPositiveSelectedPosition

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
local instance p012_GG31ActualOriginalSignedDeckMetric_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31ActualOriginalSignedDeckMetric_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31ActualOriginalSignedDeckMetric_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31ActualOriginalSignedDeckMetric_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31ActualOriginalSignedDeckMetric_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31ActualOriginalSignedDeckMetric_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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

private theorem gg31NativeReconstruct (z : Model 4) :
    tangentialProjection z + normalInclusion (normalProjection z) = z := by
  ext i
  fin_cases i <;>
    simp [tangentialProjection,normalInclusion,normalProjection,ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.inner_single_left]

private theorem gg31NativeDeckFirstTwo (n : ℕ) (k : ℤ) (z : Model 4) :
    (deckCoordinates n k z) 0 = z 0 ∧ (deckCoordinates n k z) 1 = z 1 := by
  constructor <;> simp [deckCoordinates,tangentialProjection,normalInclusion,
    ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.inner_single_left]

private theorem gg31NativeDeckProjections (n : ℕ) (k : ℤ) (z : Model 4) :
    tangentialProjection (deckCoordinates n k z) = tangentialProjection z ∧
    normalProjection (deckCoordinates n k z) =
      CompatibleCover.normalRotation (deckCircle n k) (normalProjection z) := by
  let w : Model 4 := deckCoordinates n k z
  let R := CompatibleCover.normalRotation (deckCircle n k) (normalProjection z)
  obtain ⟨h0,h1⟩ := gg31NativeDeckFirstTwo n k z
  constructor
  · change tangentialProjection w = tangentialProjection z
    unfold tangentialProjection
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,EuclideanSpace.basisFun_inner]
    rw [show w 0 = z 0 from h0, show w 1 = z 1 from h1]
  · change normalProjection w = R
    ext i
    fin_cases i
    · change (normalProjection w) (0 : Fin 2) = R 0
      rw [(gg31NativeNormalCoords w).1]
      change (tangentialProjection z + normalInclusion R) (2 : Fin 4) = R 0
      simp [tangentialProjection,normalInclusion,ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.inner_single_left]
    · change (normalProjection w) (1 : Fin 2) = R 1
      rw [(gg31NativeNormalCoords w).2]
      change (tangentialProjection z + normalInclusion R) (3 : Fin 4) = R 1
      simp [tangentialProjection,normalInclusion,ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.inner_single_left]

private theorem gg31Circle_mul_coords (c d : Circle) (v : Model 2) :
    CompatibleCover.normalRotation c (CompatibleCover.normalRotation d v) =
      CompatibleCover.normalRotation (c*d) v := by
  simp only [← gg31ActualNativeNormalRotation_eq_cover]
  let R := Complex.orthonormalBasisOneI.repr
  change R ((c : ℂ) * R.symm (R ((d : ℂ) * R.symm v))) =
    R (((c : ℂ) * (d : ℂ)) * R.symm v)
  rw [R.symm_apply_apply,mul_assoc]

private theorem gg31Circle_add_angles (n : ℕ) (k l : ℤ) :
    deckCircle n k * deckCircle n l = deckCircle n (k+l) := by
  simp only [deckCircle,← Circle.exp_add]
  congr 1
  push_cast
  ring

/-- Exact original integer deck composition, not a new abstract action. -/
theorem gg31OriginalDeckCoords_add (n : ℕ) (k l : ℤ) (z : Model 4) :
    deckCoordinates n k (deckCoordinates n l z) = deckCoordinates n (k+l) z := by
  obtain ⟨hT,hN⟩ := gg31NativeDeckProjections n l z
  change tangentialProjection (deckCoordinates n l z) +
    normalInclusion (CompatibleCover.normalRotation (deckCircle n k)
      (normalProjection (deckCoordinates n l z))) = deckCoordinates n (k+l) z
  rw [hT,hN,gg31Circle_mul_coords,gg31Circle_add_angles]
  rfl

theorem gg31OriginalDeckCoords_zero (n : ℕ) (z : Model 4) : deckCoordinates n 0 z = z := by
  unfold deckCoordinates
  have h1 : deckCircle n 0 = 1 := by simp [deckCircle]
  rw [h1, ← gg31ActualNativeNormalRotation_eq_cover]
  have hR : nativeNormalRotation ((1 : Circle) : ℂ) (normalProjection z) = normalProjection z := by
    let R := Complex.orthonormalBasisOneI.repr
    change R ((1 : ℂ) * R.symm (normalProjection z)) = normalProjection z
    simp
  rw [hR]
  exact gg31NativeReconstruct z

theorem gg31OriginalDeckCoords_axis (n : ℕ) (k : ℤ) (z : axisPlane) :
    deckCoordinates n k z.val = z.val := by
  unfold deckCoordinates
  have hz : normalProjection z.val = 0 := z.property
  simpa [hz] using gg31NativeReconstruct z.val

private theorem gg31NormSqNormal (z : Model 4) :
    ‖z‖^2 = (z 0)^2+(z 1)^2+‖normalProjection z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq z,EuclideanSpace.real_norm_sq_eq (normalProjection z),
    Fin.sum_univ_four,Fin.sum_univ_two,(gg31NativeNormalCoords z).1,(gg31NativeNormalCoords z).2]
  ring

theorem gg31OriginalDeckCoords_norm (n : ℕ) (k : ℤ) (z : Model 4) :
    ‖deckCoordinates n k z‖ = ‖z‖ := by
  obtain ⟨h0,h1⟩ := gg31NativeDeckFirstTwo n k z
  have hNor := (gg31NativeDeckProjections n k z).2
  have hs : ‖deckCoordinates n k z‖^2 = ‖z‖^2 := by
    rw [gg31NormSqNormal (deckCoordinates n k z),gg31NormSqNormal z,h0,h1,hNor,
      (CompatibleCover.normalRotation (deckCircle n k)).norm_map]
  calc
    _ = Real.sqrt (‖deckCoordinates n k z‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖z‖^2) := congrArg Real.sqrt hs
    _ = _ := Real.sqrt_sq (norm_nonneg _)

theorem gg31OriginalDeckCoords_sub (n : ℕ) (k : ℤ) (x y : Model 4) :
    deckCoordinates n k (x-y) = deckCoordinates n k x - deckCoordinates n k y := by
  simp only [deckCoordinates,map_sub]
  abel

theorem gg31OriginalDeckCoords_ball (n : ℕ) (k : ℤ) (z : axisPlane) (r : ℝ) :
    MapsTo (deckCoordinates n k) (Metric.ball z.val r) (Metric.ball z.val r) := by
  intro x hx
  change dist (deckCoordinates n k x) z.val < r
  rw [← gg31OriginalDeckCoords_axis n k z,dist_eq_norm,← gg31OriginalDeckCoords_sub,
    gg31OriginalDeckCoords_norm]
  exact (dist_eq_norm x z.val) ▸ hx

#print axioms gg31OriginalDeckCoords_add
#print axioms gg31OriginalDeckCoords_zero
#print axioms gg31OriginalDeckCoords_axis
#print axioms gg31OriginalDeckCoords_norm
#print axioms gg31OriginalDeckCoords_sub
#print axioms gg31OriginalDeckCoords_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
