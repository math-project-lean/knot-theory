import KnotHolonomy.ProofExecution20261113.OriginalTheReferenceAxisReadsTheActualTraceAtEveryDegree
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Sign.Defs
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.LocallyConstant.Basic
import KnotHolonomy.ProofExecution20261113.OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms
import KnotHolonomy.ProofExecution20261113.OriginalCyclicThreeRowsInArbitraryMetricFrames
import KnotHolonomy.ProofExecution20261113.OriginalExactCorrectionDifferentiatesTheCutoffOnThePlane
import KnotHolonomy.ProofExecution20261113.OriginalSignedPlaneCutoffRealizesTheFourDefectRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffReadingsAndDefect
import KnotHolonomy.ProofExecution20261113.OriginalChartPullbacksEvaluateOnTheLiftedFrame
import KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts
import KnotHolonomy.ProofExecution20261113.OriginalSelectedShortTimeChartsHavePhysicalCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalSmoothRealTwoFormsHaveTheirComplexChartPullbacks
import KnotHolonomy.ProofExecution20261113.OriginalOffAxisComplexPullbacksReadTheSmoothRealLift
import KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalFacesReadEveryComplementChart
import KnotHolonomy.ProofExecution20261113.OriginalSmoothRealLiftsSupplyRetainedPhysicalReadings
import KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreAndZeroRegionCoverADenseOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalDenseNativeCoefficientsDetermineAnInvariantForm
import KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPullbacksGlueAcrossTheZeroRegion
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalReadingsExtendToTheFilledAtlas
import KnotHolonomy.ProofExecution20261113.OriginalFilledReadingsKeepTheEntireRegularSection
import KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesUseOneRegularSection
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsPullBackThePhysicalMetric
import KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsArePhysicalIsometries
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsUseThePhysicalOrientation
import KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsPreserveThePhysicalOrientation
import KnotHolonomy.ProofExecution20261113.OriginalShortChartLiftsAPositivePhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalShortChartSectionsShareAPositiveFrame
import KnotHolonomy.ProofExecution20261113.OriginalThreeReadingsAgreeInEquallyOrientedMetricFrames
import KnotHolonomy.ProofExecution20261113.OriginalPositiveNativeFramesPreserveAllThreeLocalReadings
import KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesHaveCommonFrameReadings
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactSelectionBoundsAllInvariantTestForms
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCutHasExactScalarTransport
import KnotHolonomy.ProofExecution20261113.OriginalCompactSelectionTransportsThreePhysicalReadings
import KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect
import KnotHolonomy.ProofExecution20261113.OriginalNativeStarAndProjectedSixReadings
import KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeTwoFormSuppliesAPureNeutralTarget
import KnotHolonomy.ProofExecution20261113.OriginalNativePureTargetReadsThePositiveProjectionOfEverySmoothForm
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreOrthogonalityForcesAConstantScalar
import KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsPassEveryFlatCoreTest
import KnotHolonomy.ProofExecution20261113.OriginalPureTwoFormTargetsLieInTheFlatCoreClosure
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlTwoFormEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlSixColourReadings
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlProjectedSixReadings
import KnotHolonomy.ProofExecution20261113.OriginalSelectedProjectedReadingsHaveEnergyMajorants
import KnotHolonomy.ProofExecution20261113.OriginalSelectedProjectedSourceReadingsApproximate
import KnotHolonomy.ProofExecution20261113.OriginalFlatSourceColourFormAndExteriorDerivative
import KnotHolonomy.ProofExecution20261113.OriginalFlatSourceOppositeSquareAndCyclePeriod
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactAtlasAdmitsSmoothScalarSplitting
import KnotHolonomy.ProofExecution20261113.OriginalNativeExteriorIntegralFollowsFromLocalReadings
import KnotHolonomy.ProofExecution20261113.OriginalNativePatchReadsItsTrueNormalizedMeasure
import KnotHolonomy.ProofExecution20261113.OriginalNativePatchLiftsItsCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalNativePatchExteriorIntegralVanishes
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorReadingsHaveZeroIntegral
import KnotHolonomy.ProofExecution20261113.OriginalNativeVolumeDensityReadsTheActualFourForm
import KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAgreeOnAllLifts
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorFormReadsEveryLift
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure
import KnotHolonomy.ProofExecution20261113.OriginalNativeNeutralExteriorSquareHasZeroPhysicalIntegral
import KnotHolonomy.ProofExecution20261113.OriginalSmoothNeutralProjectionAdmitsAnIsotropicApproximation
import KnotHolonomy.ProofExecution20261113.OriginalNativeMixedExteriorProductHasActualDifferential
import KnotHolonomy.ProofExecution20261113.OriginalNativeMixedPairingIsTheExteriorDefect
import KnotHolonomy.ProofExecution20261113.OriginalProjectedCauchyFormsHaveNonpositiveLimitingIntersection
import KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAreContinuous
import KnotHolonomy.ProofExecution20261113.OriginalNativeSmoothIntersectionAndDefectAreIntegrable
import KnotHolonomy.ProofExecution20261113.OriginalNativeIntersectionIsNonpositiveFromThreeScalarErrors
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameWithSupportFromTimeTwo
import KnotHolonomy.ProofExecution20261113.OriginalIntersectionWithIntegrableMajorant
import KnotHolonomy.ProofExecution20261113.OriginalVanishingFromEquivalentReadings
import KnotHolonomy.ProofExecution20261113.OriginalVanishingFromNativeCutoffGerms
import KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffVanishingWithIndependentThreeFrame
import KnotHolonomy.ProofExecution20261113.OriginalOpenEndSupportedChartPairingLimitIsNonpositive

noncomputable section
set_option autoImplicit false
set_option Elab.async true
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 2600000
set_option maxHeartbeats 200000000
open Set Filter Topology MeasureTheory Function Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Topology BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts (SourceWorkingDisk)
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy (actualGeometryConditions_withWeight)
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualReferenceIndexReduction ActualRegularOriginalHighFredholm
open ActualReferencePairClosure ActualReferencePairValueFaithful
open ActualReferencePairOutputWeightTransport ActualReferencePairFredholm
open P037SameWitness
open Knot036 Knot036.Neck Knot036.Recolour
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalTheReferenceAxisReadsTheActualTraceAtEveryDegree
open KnotHolonomy.ProofExecution20261113.OriginalOpenEndSupportedChartPairingLimitIsNonpositive
open private fixedAtEveryDegree from KnotHolonomy.ProofExecution20261113.OriginalTheReferenceAxisReadsTheActualTraceAtEveryDegree

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReferenceHasNoPositiveTestAndTheSmallWeightedIndex

universe u

section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceOpenCollarGluing SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037SameWitness P044SurfaceExtension P044CompactSource P044GlobalColour
open P044Compensated P044CompactIntegral P044SurfaceParents P044Retained
open GP031045V2 GP031047 GP031050
open _root_.Topology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) :=
  puncturedSource_chartedSpace d.disk

variable (paired : Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

attribute [local instance] quotientTopology

private theorem localNumber_vanishes_at_the_diagonal (u₀ : ReferenceFields.Solution S)
    (hK : (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric u₀.val q
      ∂S.measure) = 4 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)^2)
    (hC : ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S u₀.val Ω →
      fullSurfaceMonopoleIntegral S.completion Ω =
        -8 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)) :
    Numbers.localNumber x d n hn S hS hAb pos anchor paired hReduction = 0 := by
  have hamb :=
    _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.reference_ambient_integral
      x d n hn S hS hAb pos anchor paired hReduction u₀
  have hs :=
    _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.signed_full_surface_integral
      x d n hn S hS hAb pos anchor paired hReduction u₀
  have ha : AxisCurvatureRelation S u₀.val (referenceAxisCurvature S hS) :=
    @_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.PH04Data.axisExists
      x d n S hS
      (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.PH04Data.ofOriginal
        x d n S hS) u₀
  have hka : (∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn paired.Q hReduction y
      ∂paired.Q.mu) = 4 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)^2 :=
    hamb.2.2.trans hK
  have hca : P044CompactIntegral.C x d n S hS hAb =
      (-8 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)) / 2 := by
    exact hs.2.2.1.trans (hs.2.2.2.1.trans (congrArg (fun z : ℝ => z/2) (hC _ ha)))
  unfold Numbers.localNumber Numbers.curvaturePart
  rw [hka,hca]
  ring

end

private def NoPositiveCut (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : Prop :=
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → F)
    (liftΓ : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
          (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := d.disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G n C,
        ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := d.disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0))

private def TwoReads (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : Prop :=
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  ∃ F : ASDClosedGraph.TwoForm S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
    (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
      = 4 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)^2 ∧
    ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
      fullSurfaceMonopoleIntegral S.completion Ω =
        -8 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)

private theorem index_one_of_zero_local_number {i j : ℤ} {a : ℝ}
    (hij : i = j) (hj : (j : ℝ) = a + 1) (ha : a = 0) : i = 1 := by
  have h : (j : ℝ) = 1 :=
    hj.trans ((congrArg (fun r : ℝ => r + 1) ha).trans (zero_add 1))
  exact hij.trans (by exact_mod_cast h)

theorem the_same_reference_supplies_both_reads :
    ∀ (_ : SourceEndpointContracts.Task0306.Input),
      ∀ (x : FloerObjects.TargetSpectralPoint),
        ∀ (n : ℕ), 3 ≤ n → ∀ _hn : 0 < n,
          (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
          ∀ (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
            (_hGeom : S.GeometryConditions) (_hp : ASDNormalConventions.PositiveNormalConvention S)
            (_hAb : AbelianBoundary S),
            ReductionEndCondition S.bundle S.normalReduction →
            ∀ (ρ₀ : Bool → ℝ) (φ₀ : ASDGeometry.Complement S.completion → ℝ),
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S ρ₀ φ₀) (fun _ => True) →
            (
              let G := S.completion;
              let P := ASDGeometry.Complement G;
              letI := G.ambientT2;
              letI := G.ambientCharts;
              letI := G.ambientManifold;
              letI : MeasurableSpace P := borel P;
              let g := S.metricData.metric;
              let μ := S.measure;
              let V₂ := EuclideanSpace ℝ (Fin 6);
              let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
              let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
              let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
              let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
              (¬ ∃ (Γ : ℕ → F)
                (liftΓ : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
                (h : P → V₂)
                (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
                (u : ℕ → P → V₂)
                (D : ℕ → P → ℝ),
                (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
                (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
                  (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
                (∀ m s, let C := (S.atlas.charts s).chart
                  ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
                    liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
                      (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
                (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
                  7 / 4 < p.2.val → ∀ q : P,
                    q.val = ASDGeometry.openEndMap (d := d.disk) side p → Γ m q = 0) ∧
                (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
                  7 / 4 < p.2.val →
                  let C := (S.atlas.charts s).chart
                  ∀ z ∈ ASDGeometry.uniformizingSource G n C,
                    ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := d.disk) side p →
                      liftΓ m s z = 0) ∧
                (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
                (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
                (∀ m, MemLp (u m) 2 μ) ∧
                MemLp h 2 μ ∧
                Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
                Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
                  atTop (𝓝 1) ∧
                (∀ m, ∀ᵐ q ∂μ,
                  let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
                  let c := chartAt (Model 4) q
                  let t := extChartAt (𝓡 4) q
                  let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
                    fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
                  let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
                    fun y => (α (t.symm y)).compContinuousLinearMap (L y)
                  let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
                  ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
                  (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
                  let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
                  let z := c q
                  let V := EuclideanSpace ℝ (Fin 3)
                  let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
                    WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
                  (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
                    (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
                    (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
                  IsOpen U ∧ z ∈ U ∧
                  ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
                  let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
                  a₀ =ᶠ[𝓝 z] a ∧
                  l z = d ∧
                  fderiv ℝ l z (f 0) = -(σ * ρ) ∧
                  (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
                  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
                  (∀ i : Fin 3,
                    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
                  (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
                  (∀ i : Fin 3,
                    ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
                      extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
                  (∀ j : Fin 4,
                    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
                      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
                  σ ^ 2 = 1 ∧
                  u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
                  2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
                  (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
                    (A : V) (W : Fin 4 → ℝ),
                  IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
                  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
                  (∀ i : Fin 3,
                    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
                  (∀ j : Fin 4,
                    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
                      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
                  u m q = six A A ∧
                  2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
                (∀ m, Integrable (D m) μ) ∧
                Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0))) ∧
            ∃ epsilon : ℝ, 0 < epsilon ∧
              ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
                (∀ side : Bool, 0 < delta side ∧ delta side < epsilon) →
                KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                  (withWeight S delta phi) (fun _ => True) →
                (
                  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
                  ∃ F : ASDClosedGraph.TwoForm S.bundle,
                    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
                    (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
                      = 4 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)^2 ∧
                    ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
                      fullSurfaceMonopoleIntegral S.completion Ω =
                        -8 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)) →
                let W := withWeight S delta phi
                ∃ D : actualGraphSource W →L[ℝ] actualGraphTarget W,
                  actualGraphRealizes W 0 D ∧ D.IsFredholm ∧ D.index = 1 := by
  intro I x
  have hN := fixedAtEveryDegree.{u} I x
  intro n hn hpos hcomp d S hS hp hAb hR ρ₀ φ₀ hw
  have h₃ : 2 < n := by omega
  let _ : NeZero n := ⟨hpos.ne'⟩
  have stable := stable_witness x d n S hS hAb hp 1 hpos
  let w₀ := stable.choose
  have hw₀ := stable.choose_spec
  have hno : NoPositiveCut x d n S := by
    let W₀ := withWeight S ρ₀ φ₀
    let G₀ := actualGeometryConditions_withWeight S hS ρ₀ φ₀
    let v₀ := (hw₀ ρ₀ φ₀).choose
    have he := openEndSupportedChartPairingLimitIsNonpositive
      x d n W₀ G₀ hAb hp 1 hpos v₀ hR hw (fun _ => 0) h₃ 1
    exact fun ht => one_pos.not_ge (he ht)
  refine ⟨hno, ?_⟩
  have fixed := hN n hn hpos hcomp d S hS hp hAb w₀
  have uniformPair := exists_actualRegularUniformReferencePairFredholm S hS
  let ε := fixed.choose
  let δ := uniformPair.choose
  have hc := fixed.choose_spec.2
  have huniform := uniformPair.choose_spec.2
  refine ⟨min ε δ, lt_min fixed.choose_spec.1 uniformPair.choose_spec.1, ?_⟩
  intro ρ φ hρ hW reads W
  let G := actualGeometryConditions_withWeight S hS ρ φ
  have both : TwoReads x d n S := reads
  have hreads := Classical.choose_spec both
  let u₀ : ReferenceFields.Solution W := ⟨Classical.choose both, hreads.1⟩
  have reduction := actualRegular_exists_reference_index_reduction W G (delta := ρ) hW
  let D := reduction.choose
  have hD := reduction.choose_spec.1
  have hF := huniform ρ (fun i => ⟨(hρ i).1,(hρ i).2.trans_le (min_le_right ε δ)⟩) φ hW D hD
  have hlow := (actualReferencePairOutput_withWeight_fredholm_index S ρ φ D hF).1
  have hh := actualReference_originalHigh_fredholm_index_eq W G (delta := ρ) hW D hD hlow
  have weighted := hw₀ ρ φ
  let v := weighted.choose
  have h1 := weighted.choose_spec (hc ρ (fun i => ⟨(hρ i).1,(hρ i).2.trans_le (min_le_left ε δ)⟩))
  have h2 := (cap_iff_integer x d n W G hAb hp 1 hpos v hR hW h₃).mp h1
  have h3 := (integer_iff_neutral x d n W G hAb hp 1 hpos v hR hW h₃).mp h2
  have h4 := (neutral_iff_residual x d n W G hAb hp 1 hpos v hR hW).mp h3
  have h5 := (residual_iff_degree x d n W G hAb hp 1 hpos v hR hW).mp h4
  have h6 := (degree_iff_uncoloured x d n W G hAb hp 1 hpos v hR hW h₃).mp h5
  have h7 := (uncoloured_iff_geometric x d n W G hAb hp 1 hpos v hR hW h₃).mp h6
  have h8 := (geometric_iff_axis x d n W G hAb hp 1 hpos v hR hW h₃ hcomp).mp h7
  have h9 := (axis_iff_trace_of_reference x d n W G hAb hp 1 hpos v hR hW u₀).mp h8
  have hv0 := (trace_iff_value x d n W G hAb hp 1 hpos v hR hW D hD hlow).mp h9
  have hz := localNumber_vanishes_at_the_diagonal
    x d n hpos W G hAb hp 1 v hR u₀ hreads.2.1 hreads.2.2
  exact ⟨D, hD, hh.1, index_one_of_zero_local_number hh.2 hv0 hz⟩

private theorem checkedExpected :
  ∀ (_ : SourceEndpointContracts.Task0306.Input),
      ∀ (x : FloerObjects.TargetSpectralPoint),
        ∀ (n : ℕ), 3 ≤ n → ∀ _hn : 0 < n,
          (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
          ∀ (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
            (_hGeom : S.GeometryConditions) (_hp : ASDNormalConventions.PositiveNormalConvention S)
            (_hAb : AbelianBoundary S),
            ReductionEndCondition S.bundle S.normalReduction →
            ∀ (ρ₀ : Bool → ℝ) (φ₀ : ASDGeometry.Complement S.completion → ℝ),
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S ρ₀ φ₀) (fun _ => True) →
            (
              let G := S.completion;
              let P := ASDGeometry.Complement G;
              letI := G.ambientT2;
              letI := G.ambientCharts;
              letI := G.ambientManifold;
              letI : MeasurableSpace P := borel P;
              let g := S.metricData.metric;
              let μ := S.measure;
              let V₂ := EuclideanSpace ℝ (Fin 6);
              let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
              let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
              let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
              let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
              (¬ ∃ (Γ : ℕ → F)
                (liftΓ : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
                (h : P → V₂)
                (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
                (u : ℕ → P → V₂)
                (D : ℕ → P → ℝ),
                (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
                (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
                  (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
                (∀ m s, let C := (S.atlas.charts s).chart
                  ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
                    liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
                      (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
                (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
                  7 / 4 < p.2.val → ∀ q : P,
                    q.val = ASDGeometry.openEndMap (d := d.disk) side p → Γ m q = 0) ∧
                (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
                  7 / 4 < p.2.val →
                  let C := (S.atlas.charts s).chart
                  ∀ z ∈ ASDGeometry.uniformizingSource G n C,
                    ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := d.disk) side p →
                      liftΓ m s z = 0) ∧
                (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
                (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
                (∀ m, MemLp (u m) 2 μ) ∧
                MemLp h 2 μ ∧
                Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
                Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
                  atTop (𝓝 1) ∧
                (∀ m, ∀ᵐ q ∂μ,
                  let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
                  let c := chartAt (Model 4) q
                  let t := extChartAt (𝓡 4) q
                  let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
                    fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
                  let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
                    fun y => (α (t.symm y)).compContinuousLinearMap (L y)
                  let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
                  ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
                  (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
                  let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
                  let z := c q
                  let V := EuclideanSpace ℝ (Fin 3)
                  let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
                    WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
                  (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
                    (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
                    (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
                  IsOpen U ∧ z ∈ U ∧
                  ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
                  let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
                  a₀ =ᶠ[𝓝 z] a ∧
                  l z = d ∧
                  fderiv ℝ l z (f 0) = -(σ * ρ) ∧
                  (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
                  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
                  (∀ i : Fin 3,
                    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
                  (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
                  (∀ i : Fin 3,
                    ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
                      extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
                  (∀ j : Fin 4,
                    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
                      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
                  σ ^ 2 = 1 ∧
                  u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
                  2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
                  (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
                    (A : V) (W : Fin 4 → ℝ),
                  IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
                  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
                  (∀ i : Fin 3,
                    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
                  (∀ j : Fin 4,
                    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
                      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
                  u m q = six A A ∧
                  2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
                (∀ m, Integrable (D m) μ) ∧
                Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0))) ∧
            ∃ epsilon : ℝ, 0 < epsilon ∧
              ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
                (∀ side : Bool, 0 < delta side ∧ delta side < epsilon) →
                KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                  (withWeight S delta phi) (fun _ => True) →
                (
                  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
                  ∃ F : ASDClosedGraph.TwoForm S.bundle,
                    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
                    (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
                      = 4 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)^2 ∧
                    ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
                      fullSurfaceMonopoleIntegral S.completion Ω =
                        -8 * (positiveDoublePointCount d.disk : ℝ) * (x.omega : ℝ)) →
                let W := withWeight S delta phi
                ∃ D : actualGraphSource W →L[ℝ] actualGraphTarget W,
                  actualGraphRealizes W 0 D ∧ D.IsFredholm ∧ D.index = 1 := the_same_reference_supplies_both_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneReferenceHasNoPositiveTestAndTheSmallWeightedIndex
