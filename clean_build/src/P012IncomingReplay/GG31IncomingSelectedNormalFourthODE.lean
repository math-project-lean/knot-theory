/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31IncomingSelectedCoherentFrame
import P012IncomingReplay.GG31IncomingSelectedMetricODEBox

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
local instance p012_GG31IncomingSelectedNormalFourthODE_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31IncomingSelectedNormalFourthODE_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31IncomingSelectedNormalFourthODE_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31IncomingSelectedNormalFourthODE_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31IncomingSelectedNormalFourthODE_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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

local instance p012_GG31IncomingSelectedNormalFourthODE_local_6 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31IncomingSelectedNormalFourthODE_local_7 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace

variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (s : Completion.Surface d.disk)

private theorem gg31FourthUpdate_prefix (z : Model 4) (a : Fin 4 → ℝ) (t : ℝ)
    (m : ℕ) (hm : m ≤ 3) :
    coordinateVertex z (Function.update a (3 : Fin 4) t) m = coordinateVertex z a m := by
  unfold coordinateVertex
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = (3 : Fin 4)
  · subst i
    have hn : ¬(3 : ℕ) < m := not_lt_of_ge hm
    simp [hn]
  · simp [Function.update_of_ne hi]

theorem originalGG07FourthClock_eq_actualPath (z : Model 4) (a : Fin 4 → ℝ) (t : ℝ) :
    coordinatePath (coordinateVertex z a 3) (3 : Fin 4) t =
      nativeClockHomeomorph z (Function.update a (3 : Fin 4) t) := by
  let b := Function.update a (3 : Fin 4) t
  have hs := coordinateVertex_step z b (3 : Fin 4)
  change coordinatePath (coordinateVertex z b 3) (3 : Fin 4) (b 3) = coordinateVertex z b 4 at hs
  have hb : b 3 = t := Function.update_self _ _ _
  have hpre : coordinateVertex z b 3 = coordinateVertex z a 3 :=
    gg31FourthUpdate_prefix z a t 3 le_rfl
  rw [hpre,hb] at hs
  exact hs.trans (coordinateVertex_eq_nativeClockMap z b)

private theorem gg31FourthUpdate_factor
    (z : Model 4) (a : Fin 4 → ℝ) (t : ℝ) (i : Fin 4) (hi : i ≠ 3) :
    coordinateStepFactor S hS s z (Function.update a (3 : Fin 4) t) i =
      coordinateStepFactor S hS s z a i := by
  have h := gg31FourthUpdate_prefix z a t i.val (Nat.le_of_lt_succ i.isLt)
  unfold coordinateStepFactor
  rw [h,Function.update_of_ne hi]

/- The actual GG16 metric field has precisely the original connection's
negative fourth-normal coefficient along its true final coordinate stage.
This is only one direction and uses no flatness theorem or old GG16ParallelFrame. -/
theorem originalGG07IncomingSelected_metricFrame_fourthODE
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart)
    (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS s z hz).clockRadius)
    (t : ℝ) (ht : t ∈ Ioo (-2*(GG14Data.ofActual S hS s z hz).clockRadius)
      (2*(GG14Data.ofActual S hS s z hz).clockRadius)) :
    let y := fun τ : ℝ => nativeClockHomeomorph z (Function.update a (3 : Fin 4) τ)
    let F := actualLocalColourField S hS s z
    let e := (EuclideanSpace.basisFun (Fin 4) ℝ) (3 : Fin 4)
    HasDerivAt (F ∘ y) ((-(referenceCoverCoefficients S hS s (y t) e)).comp (F (y t))) t := by
  intro y F e
  let P0 := (coordinateStepFactor S hS s z a 2).comp
    ((coordinateStepFactor S hS s z a 1).comp
      ((coordinateStepFactor S hS s z a 0).comp (ContinuousLinearMap.id ℝ AdjointModel)))
  have hF : F ∘ y = (fun τ => endpointWithInitialFrame S hS s (3 : Fin 4)
      ((coordinateVertex z a 3,τ),P0)) := by
    funext τ
    change nativeFourCoordinateFrame S hS s z
      (nativeClockHomeomorph z (Function.update a (3 : Fin 4) τ),
        ContinuousLinearMap.id ℝ AdjointModel) = _
    rw [nativeFourCoordinateFrame, (nativeClockHomeomorph z).symm_apply_apply]
    unfold fourCoordinateFrame
    let b := Function.update a (3 : Fin 4) τ
    change (coordinateStepFactor S hS s z b 3).comp
      ((coordinateStepFactor S hS s z b 2).comp ((coordinateStepFactor S hS s z b 1).comp
        ((coordinateStepFactor S hS s z b 0).comp (ContinuousLinearMap.id ℝ AdjointModel)))) = _
    rw [gg31FourthUpdate_factor x d S hS s z a τ 2 (by decide),
      gg31FourthUpdate_factor x d S hS s z a τ 1 (by decide),
      gg31FourthUpdate_factor x d S hS s z a τ 0 (by decide)]
    change (scaledEndpoint S hS s (3 : Fin 4) (coordinateVertex z b 3,b 3)).comp P0 = _
    have hb : b 3 = τ := Function.update_self _ _ _
    rw [gg31FourthUpdate_prefix z a τ 3 le_rfl,hb]
    rfl
  have hC : coordinateCoefficient S hS s (3 : Fin 4) (coordinateVertex z a 3,t) =
      -(referenceCoverCoefficients S hS s (y t) e) := by
    unfold coordinateCoefficient
    rw [originalGG07FourthClock_eq_actualPath]
    rfl
  have h := (GG14Data.ofActual S hS s z hz).stage_ODE a ha (3 : Fin 4) P0 t ht
  change HasDerivAt (fun τ => endpointWithInitialFrame S hS s (3 : Fin 4)
      ((coordinateVertex z a 3,τ),P0))
    ((coordinateCoefficient S hS s (3 : Fin 4) (coordinateVertex z a 3,t)).comp
      (endpointWithInitialFrame S hS s (3 : Fin 4) ((coordinateVertex z a 3,t),P0))) t at h
  rw [hC] at h
  change HasDerivAt (F ∘ y)
    ((-(referenceCoverCoefficients S hS s (y t) e)).comp ((F ∘ y) t)) t
  rw [hF]
  exact h

#print endpointWithInitialFrame
#print axioms originalGG07FourthClock_eq_actualPath
#print axioms originalGG07IncomingSelected_metricFrame_fourthODE
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
