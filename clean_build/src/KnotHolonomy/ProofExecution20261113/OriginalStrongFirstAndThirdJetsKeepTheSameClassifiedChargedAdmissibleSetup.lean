import KnotHolonomy.ProofExecution20261113.OriginalAlignedSmallCoreEscapeHasItsClassifiedChargedAdmissibleSetup
import KnotHolonomy.ProofExecution20261113.OriginalTheSixConclusionsOrTheActualEscapeWithStrongCoulombDerivativesAcrossTheCommonCover
import KnotHolonomy.ProofExecution20261113.OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
open KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
open KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy KnotHolonomy.Handoff20261011 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
open KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
open KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
open KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold
open OriginalWorkingDiskEscapeAvoidsConcentrationOnEveryActualCompactBody
open OriginalActualEscapeAtOneAdmissibleOrderAvoidsAllIntegerCoverShifts
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalWorkingDiskEscapeHasATrueSeparatedPairOrUniformlyTightEnds
open OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
open OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
open OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
open scoped ENat
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Family
open KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
open KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
open OriginalWorkingDiskEscapeIsTightOrHasSeparatedTrueMeridionalFlatCubics
open OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.Dots.Development.ReferenceConnection
open OriginalConclusionsOrASeparatedEscapeOnTheLiteralMinimizingSourceDisk
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalTwoEndNoncompactFlatChargeIsNeverSeparatedFromTheActualLattice
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open OriginalSixConclusionsOrANoncompactEscapeWithUniformlyTightActualCurvature OriginalEveryEscapingTupleWithTheFullEnergyMarginKeepsTheActualPhysicalAlignment
open OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence OriginalSixConclusionsOrAnEscapeWithAllPhysicalLimitsOnEveryCompactCore
open OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound
open OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open OriginalSixConclusionsOrTheSameActualEscapeWithSmallCoresAndClassicalCoulombRatios OriginalOneCommonRefinementOfTheActualPhysicalGaugesHasStrongFirstDerivativesOnEveryInnerWindow
open OriginalTheSixConclusionsOrTheActualEscapeWithStrongCoulombDerivativesAcrossTheCommonCover OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace
open scoped Classical
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongFirstAndThirdJetsKeepTheSameClassifiedChargedAdmissibleSetup

universe u

open private adjoint_color_dimension joint_gradient_transfer common_column_bounds from
  KnotHolonomy.ProofExecution20261113.OriginalTheSixConclusionsOrTheActualEscapeWithStrongCoulombDerivativesAcrossTheCommonCover

theorem sixConclusionsOrStrongJetsWithClassifiedChargedAdmission :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) ∨
    ∃ D : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m),
      positiveDoublePointCount D = properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
      (positiveDoublePointCount D : ℝ) < (m : ℝ) / 87 ∧
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let freq : ℝ := a
      freq = 2 / (21 * (m : ℝ)) ∧ 0 < freq ∧
      8 * ((m : ℝ) / 87) * freq^2 < x.phaseAction ∧ x.phaseAction < 3 * freq / 4 ∧
      ∃ (d₀ : ℕ) (ρ : ℝ), (d₀ = 4 ∨ d₀ = 5) ∧ 0 < ρ ∧ ρ < 1 ∧
      let ν := 21 * m * d₀
      0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) ∧
      max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (ν : ℝ) ∧
      let disk : x.WorkingDisk := ⟨OrientedDoubleTwistEmbedding.actualRepresentative m, rfl, D⟩
      let p := SourceSpectralPoint.workingPositiveCount disk
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (((B true).val.val = (referenceB m hm freq).form ∧
      ASDReference.BoundaryNormalForm ν (2*d₀) bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq β r) ∧
      (let βR : CircleForm := sourceBeta m hm freq (targetReferenceBeta m hm freq)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val freq βR rR) ∧
      (∃ F : FlatConnection K,
        F.val.val = (residueB m hm (oldResidue m a)).form ∧
        BoundaryModel.NormalForm K ν (2*d₀) F.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F.val.val freq β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
      )) ∧
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action freq +
                2 * (z : ℝ) / (ν : ℝ)))) ∧
      (∀ S : ASDSetup.Raw.{u} disk.disk ν freq, S.boundary = bd → S.BoundaryIsFlat) ∧
      (∃ R : ASDSetup.Raw.{u} disk.disk ν freq,
       ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        R.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention R ∧
        ActualFlatNormalConvention R ∧
        ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
        ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
        ActualFlatReferenceInputs R ∧
        R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
        IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        R.boundary = bd ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) R.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (R.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal R.bundle R.metricData freq R.boundary ∧
        ASDReference.JointReferenceExistenceGoal R.bundle ν freq R.boundary ∧
        ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        R.order = 4 ∧ R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧
        (∃ F : ASDClosedGraph.TwoForm R.bundle,
          ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F ∧
          let P := ASDGeometry.Complement R.completion
          letI : MeasurableSpace P := borel P
          let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F
          (∫ q, c q ∂R.measure) = 4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
        ∀ order : ℕ, 4 ≤ order →
        ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
        let U : ASDSetup.Raw.{u} disk.disk ν freq := { R with order := order }
        let T := EndpointIndexContracts.withWeight U delta weight
        U.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention U ∧
        ActualFlatNormalConvention U ∧
        ASDCharacteristicNumbers.ReductionEndCondition U.bundle U.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary U ∧ U.BoundaryIsFlat ∧
        ActualSourceFrameReads U ∧ EndFrameMeasurable U ∧ Measured U ∧
        ActualFlatReferenceInputs U ∧
        U.OriginalAdmissionOutput ∧ U.GaugeComparisonOutput ∧
        IsOpenMap (fun a : U.Solution => (Quot.mk _ a : U.ModuliCoequalizer)) ∧
        T.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention T ∧
        ActualFlatNormalConvention T ∧
        ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary T ∧ T.BoundaryIsFlat ∧
        ActualSourceFrameReads T ∧ EndFrameMeasurable T ∧ Measured T ∧
        ActualFlatReferenceInputs T ∧
        T.OriginalAdmissionOutput ∧ T.GaugeComparisonOutput ∧
        IsOpenMap (fun a : T.Solution => (Quot.mk _ a : T.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 (order - 1) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 2 (order - 2) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 order weight ∧
        T.SobolevAdmissionOutput 0 (order - 1) weight ∧
        T.SobolevAdmissionOutput 2 (order - 1) weight ∧
        ASDWeightedGauge.OriginalWeakDomainAgreementGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GaugeJetFaithfulGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GroupAdmissionGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.OriginalActionGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd ∧
        ASDWeightedGauge.OrbitEquivalenceGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        ASDWeightedGauge.ASDInvariantGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
        T.boundary = bd ∧ T.measure = R.measure ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) T.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (T.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal T.bundle T.metricData freq T.boundary ∧
        ASDReference.JointReferenceExistenceGoal T.bundle ν freq T.boundary ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        T.Configuration = U.Configuration ∧ T.Solution = U.Solution ∧
        (∀ a b : U.Configuration, T.Equivalent a b ↔ U.Equivalent a b) ∧
        (∀ a : U.Configuration, T.Reducible a ↔ U.Reducible a) ∧
        (∀ m : ℕ,
          ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.SourceSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m ∧
          ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.TargetSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m) ∧
        (∀ Z : EndpointIndexContracts.TopologyData disk.disk,
          (∀ (a : U.Configuration) (k l : ℝ),
            Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation U a k l) ∧
          (∀ k l : ℝ, Z.bulk T k l = Z.bulk U k l) ∧
          ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
            (∀ a : U.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation U a.val k l)) ∧
          ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂) ↔
            (∀ (a : U.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation U a k₁ l₁ → Z.PhysicalNumbersRelation U a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂)) ∧
          (∀ (a : U.Configuration) (j : ℤ),
            (∀ i : ℤ, U.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
            ∀ r : ℝ, Z.DefectRelation U a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
          ∀ (a : U.Configuration) (r : ℝ),
            Z.DefectRelation T a r ↔
              ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
                Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) ∧
        ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = T.measure ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        let P := ASDGeometry.Complement T.completion
        letI : MeasurableSpace P := borel P
        let f : P → ℝ := ASDConfiguration.kappaDensity T.bundle T.metricData.metric T.reference
        Integrable f μ ∧
        (∫ q, f q ∂μ) = 4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        ∀ s : Set P, MeasurableSet s →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
            ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
              4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
      ∀ S : ASDSetup.Raw.{u} disk.disk ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.boundary = bd → S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∃ b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel,
    ∀ (P₀ : CobordismPerturbations.Data disk.representative)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt disk.representative) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := disk.representative) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient disk.disk)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (fixed transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data disk.representative :=
          ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        let κ₀ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          ∃ (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
            (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
            (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∀ j, sameNativeWeakCurvature S (y j).val (H j) ∧
            ((fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            (1 - γ^2) * (‖f j‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            (ν : ℝ) * (‖f j‖^2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          (
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
          sameNativeWeakCurvature S (y n).val H →
          ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ C₀) ∧
        SameEscapingPhysicalExtraction S (fun n => (y n).val) H ∧
        SameSmallPhysicalRatioExtraction S (fun n => (y n).val) H ∧
        SameActualStrongFirstExtraction S (fun n => (y n).val) H b₀ ∧
        SameActualStrongThirdExtraction S (fun n => (y n).val) H b₀ ∧
        (∀ (a : Completion.Ambient disk.disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk.disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk.disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk.disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk.disk) (U : ℕ → Set (NativeP S)),
          (∀ O : Set (Completion.Ambient disk.disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          (∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x) ∧
      let h := fun p : NativeP S => actualCompletedHeight disk.disk p.val
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) := by
  intro m hm
  rcases KnotHolonomy.ProofExecution20261113.OriginalAlignedSmallCoreEscapeHasItsClassifiedChargedAdmissibleSetup.sixConclusionsOrAlignedSmallCoreEscapeWithClassifiedChargedAdmission.{u}
      m hm with hsix | ⟨D, hD, hlt, a, ha, hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ,
        hρlt, hν, hcompat, hgap, B, hpacket, hflat, hcharged, hsetups⟩
  · exact Or.inl hsix
  refine Or.inr ⟨D, hD, hlt, a, ha, ?_⟩
  intro x freq
  refine ⟨hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ, hρlt, ?_⟩
  intro ν
  refine ⟨hν, hcompat, hgap, ?_⟩
  intro disk p K
  refine ⟨B, ?_⟩
  intro bd
  refine ⟨hpacket, hflat, hcharged, ?_⟩
  intro S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hbd hG hMeasured hNormal hFrames href
  obtain ⟨oldBudget, _, _, body⟩ :=
    hsetups S hbd hG hMeasured hNormal hFrames href
  obtain ⟨jetsBudget, _, firstOnRefinement⟩ :=
    the_actual_weak_zero_rows_on_the_aligned_cover_have_a_single_refinement_with_strong_first_jets.{u}
      disk.representative ν hν
  have budgetChoices := fun e : Bool =>
    joint_gradient_transfer (ASDGeometry.endKnot (K := disk.representative) e)
      ν hν (oldBudget e) (jetsBudget e)
  let budget := fun e : Bool => Classical.choose (budgetChoices e)
  have budgetProof := fun e : Bool => Classical.choose_spec (budgetChoices e)
  let b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel :=
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).reindex (finCongr adjoint_color_dimension)
  refine ⟨b₀, ?_⟩
  intro P₀ VP hcut hdisk initial
  choose P₁ T₁ V₁ first using fun e : Bool =>
    (budgetProof e).2.2.2 (P₀.family e) (VP e)
  have hν' : 0 < ν := by exact_mod_cast hν
  obtain ⟨Q, T₂, VQ, second, prior⟩ :=
    one_choice_before_the_zeros_gives_strong_third_order_convergence_on_the_same_actual_physical_cover
      S hG hν' hNormal (hflat S hbd) hFrames P₁ P₀.cutoff P₀.bump (by
        intro e i
        rw [(first e).1]
        exact hdisk e i) (by
        intro e
        refine ⟨hcut.cutoff_smooth e, hcut.bump_smooth e, ?_⟩
        intro t ht
        exact ⟨hcut.cutoff_zero e t ht, image_eq_zero_of_notMem_tsupport
          (fun h => (not_lt_of_ge ht) (hcut.bump_support e h).1)⟩)
      budget V₁ initial
  refine ⟨Q, fun e => (T₁ e).comp (T₂ e), VQ, ?_, ?_⟩
  · intro e P R T
    obtain ⟨gen₁, _, weight₁, norm₁, coeff₁, series₁, grad₁, atom₁, bound₁⟩ := first e
    obtain ⟨gen₂, weight₂, norm₂, coeff₂, series₂, grad₂, atom₂, columns⟩ := second e
    refine ⟨gen₂.trans gen₁, fun i => (weight₁ i).1.trans (weight₂ i).1, ?_,
      fun p i => (coeff₁ (T₂ e p) i).trans (coeff₂ p i),
      fun p A => (series₁ (T₂ e p) A).trans (series₂ p A),
      fun p A => (grad₂ p A).trans (grad₁ (T₂ e p) A),
      fun i A => (atom₂ i A).trans (atom₁ i A), columns, ?_⟩
    · exact ((T₁ e).opNorm_comp_le (T₂ e)).trans
        ((mul_le_mul norm₁ norm₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    · intro p A
      rw [grad₂ p A]
      have hp : ‖T₂ e p‖ ≤ ‖p‖ :=
        ((T₂ e).le_opNorm p).trans
          ((mul_le_mul_of_nonneg_right norm₂ (norm_nonneg _)).trans_eq (one_mul _))
      exact (bound₁ (T₂ e p) A).mono fun _ h =>
        h.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  intro Z old
  obtain ⟨R₀, localBody⟩ := body Z
  obtain ⟨R₁, firstInner⟩ := firstOnRefinement S hG hNormal (hflat S hbd) hFrames b₀ Z
  -- Reserve one common column for the original escape AND the first-order proof.
  -- The remaining columns preserve every previously supplied column as before.
  let reserved : ℕ → ℕ → ℝ≥0 := fun i j => Nat.casesOn j (max (R₀ i) (R₁ i)) (old i)
  obtain ⟨further, keep, third⟩ := prior (Z 0).frameChart Z reserved
  refine ⟨further, fun a => keep (a+1), ?_⟩
  intro value C₄ hC₄ himage hZ
  obtain ⟨D₁, Ω, htable, escape⟩ := localBody value further hZ
  refine ⟨D₁, Ω, htable, ?_⟩
  intro fixed transition γ ε C M L B₁ b P V path X R q hg0 hg hb hg8 hb1 hsel
    base hreg chart hsource hzero κ₀
  obtain ⟨y, f, a₁, z, F, W, H, htrace, henergy, hcontrol, htail⟩ :=
    escape P V γ ε C M L B₁ b hg0 hg hb hg8 hb1 hsel base hreg chart hsource hzero
  obtain ⟨j₀, hcol⟩ := keep 0
  have hcut' : P.CutoffConditions :=
    ⟨hcut.cutoff_smooth, hcut.bump_smooth, hcut.cutoff_zero, hcut.cutoff_one,
      hcut.cutoff_bounds, hcut.bump_support, hcut.bump_nonzero⟩
  have common : ∃ j : ℕ, ∀ i, max (R₀ i) (R₁ i) ≤ further i j :=
    ⟨j₀, fun i => (hcol i).ge⟩
  obtain ⟨j₁, hcol₀, hcol₁⟩ := common_column_bounds R₀ R₁ further common
  have hweights (e : Bool) (i : ℕ) :
      budget e ((P.family e).generator i) ≤ (P.family e).weight i :=
    ((second e).2.1 i).2
  have hweights₀ (e : Bool) (i : ℕ) :
      oldBudget e ((P.family e).generator i) ≤ (P.family e).weight i :=
    ((budgetProof e).2.1 _).trans (hweights e i)
  have hweights₁ (e : Bool) (i : ℕ) :
      jetsBudget e ((P.family e).generator i) ≤ (P.family e).weight i :=
    ((budgetProof e).2.2.1 _).trans (hweights e i)
  obtain ⟨point, extraction, ratios, rest⟩ := hcontrol ⟨j₁, hcol₀⟩ hcut' hweights₀
  have hweak := fun n => (henergy n).1
  -- Apply the first-jet provider to this very sequence and its original weak curvatures.
  have jets : SameActualStrongFirstExtraction S (fun n => (y n).val) H b₀ := by
    obtain ⟨C₀, hC₀, hphysical⟩ := point
    exact firstInner value further D₁ Ω htable ⟨j₁, hcol₁⟩
      P.family V path γ ε C M L B₁ b (fun n => (y n).val)
      a₁ z F W H htrace hweak
      ⟨C₀, hC₀, fun n => hphysical n (H n) (hweak n)⟩ hweights₁ ratios
  refine ⟨y, f, a₁, z, F, W, H, htrace, henergy,
    ⟨point, extraction, ratios, jets, ?_, rest⟩, htail⟩
  exact third value D₁ Ω htable C₄ hC₄ himage fixed transition γ ε C M L B₁ b
    (fun j => (y j).val) H a₁ z F W b₀ htrace hweak jets

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) ∨
    ∃ D : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m),
      positiveDoublePointCount D = properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
      (positiveDoublePointCount D : ℝ) < (m : ℝ) / 87 ∧
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let freq : ℝ := a
      freq = 2 / (21 * (m : ℝ)) ∧ 0 < freq ∧
      8 * ((m : ℝ) / 87) * freq^2 < x.phaseAction ∧ x.phaseAction < 3 * freq / 4 ∧
      ∃ (d₀ : ℕ) (ρ : ℝ), (d₀ = 4 ∨ d₀ = 5) ∧ 0 < ρ ∧ ρ < 1 ∧
      let ν := 21 * m * d₀
      0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) ∧
      max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (ν : ℝ) ∧
      let disk : x.WorkingDisk := ⟨OrientedDoubleTwistEmbedding.actualRepresentative m, rfl, D⟩
      let p := SourceSpectralPoint.workingPositiveCount disk
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (((B true).val.val = (referenceB m hm freq).form ∧
      ASDReference.BoundaryNormalForm ν (2*d₀) bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq β r) ∧
      (let βR : CircleForm := sourceBeta m hm freq (targetReferenceBeta m hm freq)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val freq βR rR) ∧
      (∃ F : FlatConnection K,
        F.val.val = (residueB m hm (oldResidue m a)).form ∧
        BoundaryModel.NormalForm K ν (2*d₀) F.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F.val.val freq β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
      )) ∧
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action freq +
                2 * (z : ℝ) / (ν : ℝ)))) ∧
      (∀ S : ASDSetup.Raw.{u} disk.disk ν freq, S.boundary = bd → S.BoundaryIsFlat) ∧
      (∃ R : ASDSetup.Raw.{u} disk.disk ν freq,
       ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        R.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention R ∧
        ActualFlatNormalConvention R ∧
        ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
        ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
        ActualFlatReferenceInputs R ∧
        R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
        IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        R.boundary = bd ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) R.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (R.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal R.bundle R.metricData freq R.boundary ∧
        ASDReference.JointReferenceExistenceGoal R.bundle ν freq R.boundary ∧
        ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        R.order = 4 ∧ R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧
        (∃ F : ASDClosedGraph.TwoForm R.bundle,
          ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F ∧
          let P := ASDGeometry.Complement R.completion
          letI : MeasurableSpace P := borel P
          let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F
          (∫ q, c q ∂R.measure) = 4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
        ∀ order : ℕ, 4 ≤ order →
        ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
        let U : ASDSetup.Raw.{u} disk.disk ν freq := { R with order := order }
        let T := EndpointIndexContracts.withWeight U delta weight
        U.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention U ∧
        ActualFlatNormalConvention U ∧
        ASDCharacteristicNumbers.ReductionEndCondition U.bundle U.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary U ∧ U.BoundaryIsFlat ∧
        ActualSourceFrameReads U ∧ EndFrameMeasurable U ∧ Measured U ∧
        ActualFlatReferenceInputs U ∧
        U.OriginalAdmissionOutput ∧ U.GaugeComparisonOutput ∧
        IsOpenMap (fun a : U.Solution => (Quot.mk _ a : U.ModuliCoequalizer)) ∧
        T.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention T ∧
        ActualFlatNormalConvention T ∧
        ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary T ∧ T.BoundaryIsFlat ∧
        ActualSourceFrameReads T ∧ EndFrameMeasurable T ∧ Measured T ∧
        ActualFlatReferenceInputs T ∧
        T.OriginalAdmissionOutput ∧ T.GaugeComparisonOutput ∧
        IsOpenMap (fun a : T.Solution => (Quot.mk _ a : T.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 (order - 1) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 2 (order - 2) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 order weight ∧
        T.SobolevAdmissionOutput 0 (order - 1) weight ∧
        T.SobolevAdmissionOutput 2 (order - 1) weight ∧
        ASDWeightedGauge.OriginalWeakDomainAgreementGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GaugeJetFaithfulGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GroupAdmissionGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.OriginalActionGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd ∧
        ASDWeightedGauge.OrbitEquivalenceGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        ASDWeightedGauge.ASDInvariantGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
        T.boundary = bd ∧ T.measure = R.measure ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) T.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (T.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal T.bundle T.metricData freq T.boundary ∧
        ASDReference.JointReferenceExistenceGoal T.bundle ν freq T.boundary ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        T.Configuration = U.Configuration ∧ T.Solution = U.Solution ∧
        (∀ a b : U.Configuration, T.Equivalent a b ↔ U.Equivalent a b) ∧
        (∀ a : U.Configuration, T.Reducible a ↔ U.Reducible a) ∧
        (∀ m : ℕ,
          ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.SourceSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m ∧
          ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.TargetSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m) ∧
        (∀ Z : EndpointIndexContracts.TopologyData disk.disk,
          (∀ (a : U.Configuration) (k l : ℝ),
            Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation U a k l) ∧
          (∀ k l : ℝ, Z.bulk T k l = Z.bulk U k l) ∧
          ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
            (∀ a : U.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation U a.val k l)) ∧
          ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂) ↔
            (∀ (a : U.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation U a k₁ l₁ → Z.PhysicalNumbersRelation U a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂)) ∧
          (∀ (a : U.Configuration) (j : ℤ),
            (∀ i : ℤ, U.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
            ∀ r : ℝ, Z.DefectRelation U a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
          ∀ (a : U.Configuration) (r : ℝ),
            Z.DefectRelation T a r ↔
              ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
                Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) ∧
        ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = T.measure ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        let P := ASDGeometry.Complement T.completion
        letI : MeasurableSpace P := borel P
        let f : P → ℝ := ASDConfiguration.kappaDensity T.bundle T.metricData.metric T.reference
        Integrable f μ ∧
        (∫ q, f q ∂μ) = 4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        ∀ s : Set P, MeasurableSet s →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
            ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
              4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
      ∀ S : ASDSetup.Raw.{u} disk.disk ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.boundary = bd → S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∃ b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel,
    ∀ (P₀ : CobordismPerturbations.Data disk.representative)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt disk.representative) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := disk.representative) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient disk.disk)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (fixed transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data disk.representative :=
          ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        let κ₀ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          ∃ (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
            (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
            (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∀ j, sameNativeWeakCurvature S (y j).val (H j) ∧
            ((fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            (1 - γ^2) * (‖f j‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            (ν : ℝ) * (‖f j‖^2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          (
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
          sameNativeWeakCurvature S (y n).val H →
          ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ C₀) ∧
        SameEscapingPhysicalExtraction S (fun n => (y n).val) H ∧
        SameSmallPhysicalRatioExtraction S (fun n => (y n).val) H ∧
        SameActualStrongFirstExtraction S (fun n => (y n).val) H b₀ ∧
        SameActualStrongThirdExtraction S (fun n => (y n).val) H b₀ ∧
        (∀ (a : Completion.Ambient disk.disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk.disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk.disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk.disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk.disk) (U : ℕ → Set (NativeP S)),
          (∀ O : Set (Completion.Ambient disk.disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          (∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x) ∧
      let h := fun p : NativeP S => actualCompletedHeight disk.disk p.val
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) := sixConclusionsOrStrongJetsWithClassifiedChargedAdmission.{u}

end KnotHolonomy.ProofExecution20261113.OriginalStrongFirstAndThirdJetsKeepTheSameClassifiedChargedAdmissibleSetup
