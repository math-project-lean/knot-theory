import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand
import KnotHolonomy.ProofExecution20261113.OriginalOneQuantitativeMarginKillsBothActualCutCharges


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
open OriginalTheSameStrongPhysicalCoverHasActualContinuousGaugesOnEachCompactCore
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalPerturbationUncutGradientMeasure
open KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
open KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
open OriginalSmoothCoreHasVanishingTwoEndBandIntegrals

namespace KnotHolonomy.ProofExecution20261113.OriginalAllSixConclusionsReduceToOneZeroUniverseChargedEscape

universe u

theorem all_six_conclusions_reduce_to_one_zero_universe_charged_escape :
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
      ∃ (B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e)) (F₀ : FlatConnection K),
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
      (F₀.val.val = (residueB m hm (oldResidue m a)).form ∧
        BoundaryModel.NormalForm K ν (2*d₀) F₀.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F₀.val.val freq β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F₀) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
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
      (∀ S : ASDSetup.Raw.{0} disk.disk ν freq, S.boundary = bd → S.BoundaryIsFlat) ∧
      (let L := 2 * Real.pi ^ 2 * min x.phaseAction (freq / 30)
      let Λ := fun (σ z : ℤ) =>
        2 * Real.pi ^ 2 * ((σ : ℝ) * x.phaseAction + 2 * (z : ℝ) / (ν : ℝ))
      let V := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
      ∃ Δ : ℝ, 0 < Δ ∧ V + 4 * Δ ≤ L ∧
      ∀ (T Q P : ℝ) (J : Bool → ℝ) (σ z : ℤ),
        0 ≤ P → P ≤ Δ → 0 ≤ T → T ≤ V + Δ → Q ≤ T → T ≤ Q + P →
        |J true| + |J false| ≤ Δ → |σ| ≤ 1 → Q - J true + J false = Λ σ z →
        σ = 0 ∧ z = 0 ∧ |Q| ≤ |J true| + |J false| ∧
        T ≤ |J true| + |J false| + P ∧
        (∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
          |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0)) ∧
      ∀ S : ASDSetup.Raw.{0} disk.disk ν freq,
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
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data disk.representative :=
          ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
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
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
            (∀ e, ActualUncutEndRead S e (c e)) ∧
            ∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
              actualTimedLift S P.family V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
              let β := fun e (q : ℝ × EndBase K e) =>
                if ht : 1 < q.1 then
                  formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                    formRows ν (B e).val q.2
                else 0
              let density := fun e (q : ℝ × EndBase K e) =>
                ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
              let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                        (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                        MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                        MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                        (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                          (2 * C e)^2 * ‖U‖^2 ∧
                        (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                          (fun A₁ =>
                          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative,
                            KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A₁.val)
                          (fun A₁ =>
                          ∃ (J : FlatConnection K)
                            (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
                            (J = B true ∨ J = F₀) ∧
                              KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A₁.val) e A₀)
              let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ (G : Lp Triples 2 μ),
                    sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                    (∀ᵐ y₀ ∂μ,
                      let q := (c e (endTimeCylinder K e (t,y₀))).val
                      ‖readOriginalFullCurvature S
                        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                          (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                      ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                        ‖U y₀‖^2 + ‖T‖^2) ∧
                    MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                    (‖U‖ < ε e → Classified e t ht U)
              (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
                ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
                  ∃ U, Good e t ht U) ∧
              (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
                let D := fun e (s : ℝ) =>
                  ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                  ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                    ∫ s in Ioc r (r+1), D false s + D true s) ∧
              let D := fun e (s : ℝ) =>
                ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
              let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e)
              (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
                IntegrableOn (D e) (Ioi 1) volume ∧
                Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
              Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
              ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
                  ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                    (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                      cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                      cost e t (U e) < η) ∧
                    cost false t (U false) + cost true t (U true) < η) ∧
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
        SamePhysicalStrongCoreExtraction S (fun n => (y n).val) H b₀ ∧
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
  rcases OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand.sixConclusionsOrClassifiedSmallBandTimesWithChargedAdmission.{0} m hm with
    hsix | ⟨D, hD, hlt, a, ha, hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ,
      hρlt, hν, hcompat, hgap, B, F₀, hpacket, hflat, _hcharged, hsetups⟩
  · rcases OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand.sixConclusionsOrClassifiedSmallBandTimesWithChargedAdmission.{u} m hm with
      hu | ⟨D, hD, hlt, _⟩
    · exact Or.inl hu
    have hc : Nat.ceil ((m : ℝ) / 87) ≤ positiveDoublePointCount D :=
      hsix.2.2.1.trans_eq hD.symm
    exact False.elim (hlt.not_ge ((Nat.le_ceil _).trans (Nat.cast_le.mpr hc)))
  refine Or.inr ⟨D, hD, hlt, a, ha, ?_⟩
  intro x freq
  refine ⟨hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ, hρlt, ?_⟩
  intro ν
  refine ⟨hν, hcompat, hgap, ?_⟩
  intro disk p K
  refine ⟨B, F₀, ?_⟩
  intro bd
  refine ⟨hpacket, hflat, ?_, hsetups⟩
  exact OriginalOneQuantitativeMarginKillsBothActualCutCharges.one_quantitative_margin_kills_both_actual_cut_charges
    x hfreq hpos hlo d₀ ν hd₀ hν hcompat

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
      ∃ (B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e)) (F₀ : FlatConnection K),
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
      (F₀.val.val = (residueB m hm (oldResidue m a)).form ∧
        BoundaryModel.NormalForm K ν (2*d₀) F₀.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F₀.val.val freq β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F₀) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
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
      (∀ S : ASDSetup.Raw.{0} disk.disk ν freq, S.boundary = bd → S.BoundaryIsFlat) ∧
      (let L := 2 * Real.pi ^ 2 * min x.phaseAction (freq / 30)
      let Λ := fun (σ z : ℤ) =>
        2 * Real.pi ^ 2 * ((σ : ℝ) * x.phaseAction + 2 * (z : ℝ) / (ν : ℝ))
      let V := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
      ∃ Δ : ℝ, 0 < Δ ∧ V + 4 * Δ ≤ L ∧
      ∀ (T Q P : ℝ) (J : Bool → ℝ) (σ z : ℤ),
        0 ≤ P → P ≤ Δ → 0 ≤ T → T ≤ V + Δ → Q ≤ T → T ≤ Q + P →
        |J true| + |J false| ≤ Δ → |σ| ≤ 1 → Q - J true + J false = Λ σ z →
        σ = 0 ∧ z = 0 ∧ |Q| ≤ |J true| + |J false| ∧
        T ≤ |J true| + |J false| + P ∧
        (∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
          |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0)) ∧
      ∀ S : ASDSetup.Raw.{0} disk.disk ν freq,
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
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data disk.representative :=
          ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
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
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
            (∀ e, ActualUncutEndRead S e (c e)) ∧
            ∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
              actualTimedLift S P.family V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
              let β := fun e (q : ℝ × EndBase K e) =>
                if ht : 1 < q.1 then
                  formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                    formRows ν (B e).val q.2
                else 0
              let density := fun e (q : ℝ × EndBase K e) =>
                ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
              let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                        (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                        MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                        MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                        (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                          (2 * C e)^2 * ‖U‖^2 ∧
                        (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                          (fun A₁ =>
                          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative,
                            KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A₁.val)
                          (fun A₁ =>
                          ∃ (J : FlatConnection K)
                            (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
                            (J = B true ∨ J = F₀) ∧
                              KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A₁.val) e A₀)
              let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ (G : Lp Triples 2 μ),
                    sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                    (∀ᵐ y₀ ∂μ,
                      let q := (c e (endTimeCylinder K e (t,y₀))).val
                      ‖readOriginalFullCurvature S
                        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                          (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                      ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                        ‖U y₀‖^2 + ‖T‖^2) ∧
                    MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                    (‖U‖ < ε e → Classified e t ht U)
              (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
                ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
                  ∃ U, Good e t ht U) ∧
              (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
                let D := fun e (s : ℝ) =>
                  ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                  ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                    ∫ s in Ioc r (r+1), D false s + D true s) ∧
              let D := fun e (s : ℝ) =>
                ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
              let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e)
              (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
                IntegrableOn (D e) (Ioi 1) volume ∧
                Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
              Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
              ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
                  ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                    (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                      cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                      cost e t (U e) < η) ∧
                    cost false t (U false) + cost true t (U true) < η) ∧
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
        SamePhysicalStrongCoreExtraction S (fun n => (y n).val) H b₀ ∧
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
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) := all_six_conclusions_reduce_to_one_zero_universe_charged_escape.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllSixConclusionsReduceToOneZeroUniverseChargedEscape
