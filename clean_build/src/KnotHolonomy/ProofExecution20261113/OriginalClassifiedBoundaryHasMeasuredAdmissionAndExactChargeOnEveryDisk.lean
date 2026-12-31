import KnotHolonomy.ProofExecution20261113.OriginalOneBorelEndSelectionAdmitsEveryOrderAndWeight
import KnotHolonomy.ProofExecution20261113.OriginalClassifiedNativeBoundarySuppliesTheSameChargedMeasuredFramesOnEveryDisk

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 82000000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology Bundle

open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalOneSpectralBoundarySuppliesChargedMeasuredFramesOnEveryDisk
open OriginalEveryGivenNativeBoundaryCarriesItsOwnFlatClassificationsAndCubicLattice

open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
  (ActualFlatNormalConvention ActualFlatReferenceInputs)

namespace KnotHolonomy.ProofExecution20261113.OriginalClassifiedBoundaryHasMeasuredAdmissionAndExactChargeOnEveryDisk

universe u

open OriginalOneBorelEndSelectionAdmitsEveryOrderAndWeight
open OriginalClassifiedNativeBoundarySuppliesTheSameChargedMeasuredFramesOnEveryDisk

/-- The flat classifications, cubic lattice, real rim periods and charged
reference all use one boundary. The only new selection for each disk is the
end geometry and its native connection. -/
theorem classifiedBoundaryHasMeasuredAdmissionAndExactChargeOnEveryDisk :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      ((((B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) ∧
      (let βR : CircleForm := sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val x.val βR rR) ∧
      (∃ F : FlatConnection K,
        F.val.val = (residueB m hm (oldResidue m x)).form ∧
        BoundaryModel.NormalForm K ν ell F.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F.val.val x.val β r) ∧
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
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ))))) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 ∧
  ∀ d : ImmersedDisk K,
  ∃ R : ASDSetup.Raw.{u} d ν x.val,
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
    ASDReference.BoundaryNormalForm ν ell R.boundary ∧
    (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
      (R.boundary e).val x.val (β e) (r e)) ∧
    ASDReference.ReferenceExistenceGoal R.bundle R.metricData x.val R.boundary ∧
    ASDReference.JointReferenceExistenceGoal R.bundle ν x.val R.boundary ∧
    ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    R.order = 4 ∧ R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧
    (∃ F : ASDClosedGraph.TwoForm R.bundle,
      ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F ∧
      let P := ASDGeometry.Complement R.completion
      letI : MeasurableSpace P := borel P
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F
      (∫ q, c q ∂R.measure) = 4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
      (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν x.val := { R with order := order }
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
    ASDReference.BoundaryNormalForm ν ell T.boundary ∧
    (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
      (T.boundary e).val x.val (β e) (r e)) ∧
    ASDReference.ReferenceExistenceGoal T.bundle T.metricData x.val T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν x.val T.boundary ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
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
    (∀ Z : EndpointIndexContracts.TopologyData d,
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
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    let P := ASDGeometry.Complement T.completion
    letI : MeasurableSpace P := borel P
    let f : P → ℝ := ASDConfiguration.kappaDensity T.bundle T.metricData.metric T.reference
    Integrable f μ ∧
    (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    ∀ s : Set P, MeasurableSet s →
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
        ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
          4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
      (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 := by
  intro m hm x hx ν ell hν hc K
  have hNat : 0 < ν := by exact_mod_cast hν
  obtain ⟨B, hPacket, hFlat, β, r, hCollar, hOut, hIn, hDisks⟩ :=
    classifiedNativeBoundarySuppliesTheSameChargedMeasuredFramesOnEveryDisk.{u}
      m hm x hx ν ell hν hc
  refine ⟨B, hPacket, hFlat, β, r, hCollar, hOut, hIn, ?_⟩
  intro d
  obtain ⟨S, hg, hp, hr, hReads, hb, _hf, ha, hNormal, hNative,
    hReference, hJoint, hi, hk, hn, ho, hw, hd, hForms, hSourceChoices⟩ :=
    hDisks d
  obtain ⟨H, D, hGeom, hPos, hConvention, hReduction, hAbelian, hBoundaryFlat,
    hFrames, hEnd, hMeasured, hFlatInputs, hAdmission, hGauge, hOpen,
    hExtension, hAgreement, hChoices⟩ :=
    oneBorelEndSelectionAdmitsEveryOrderAndWeight S hNat hg hp ha hReads hr
  let R : ASDSetup.Raw.{u} d ν x.val := { S with endGeometry := H, nativeEnd := D }
  refine ⟨R, hGeom, hPos, hConvention, hReduction, hAbelian, hBoundaryFlat,
    hFrames, hEnd, hMeasured, hFlatInputs, hAdmission, hGauge, hOpen,
    hExtension, hAgreement, hb, hNormal, hNative, hReference, hJoint,
    hi, hk, hn, ho, hw, hd, hForms, ?_⟩
  intro order horder weight delta U T
  obtain ⟨gu, pu, nu, ru, au, fu, su, eu, mu, bu, admU, cmpU, openU,
    gt, pt, nt, rt, at', ft, st, et, mt, bt, admT, cmpT, openT,
    hExt, hWeak, hConfig, hEquation, hDeformation, hScalar, hSelfDual,
    hMaximal, hFaithful, hGroup, hAction, hOrbits, hInvariant,
    hOrder, hWeight, hDelta, hC, hS, hEq, hRed, hLinear, hPhysical⟩ :=
    hChoices order horder weight delta
  -- Only metric and reference data are read back from the old setup.
  -- The comparison of solution spaces comes from the new end selection.
  obtain ⟨_gu, _pu, _ru, _su, _gt, _pt, _rt, _st, _to, _tw, _td,
    hBd, hMeasure, _tf, _ta, hTNormal, hTNative, hTReference, hTJoint,
    hTInt, hTKappa, hTScaled, _tc, _ts, _teq, _tred, _tlin, _tphys, hVolume⟩ :=
    hSourceChoices order horder weight delta
  exact ⟨gu, pu, nu, ru, au, fu, su, eu, mu, bu, admU, cmpU, openU,
    gt, pt, nt, rt, at', ft, st, et, mt, bt, admT, cmpT, openT,
    hExt, hWeak, hConfig, hEquation, hDeformation, hScalar, hSelfDual,
    hMaximal, hFaithful, hGroup, hAction, hOrbits, hInvariant,
    hOrder, hWeight, hDelta, hBd, hMeasure, hTNormal, hTNative,
    hTReference, hTJoint, hTInt, hTKappa, hTScaled,
    hC, hS, hEq, hRed, hLinear, hPhysical, hVolume⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      ((((B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) ∧
      (let βR : CircleForm := sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val x.val βR rR) ∧
      (∃ F : FlatConnection K,
        F.val.val = (residueB m hm (oldResidue m x)).form ∧
        BoundaryModel.NormalForm K ν ell F.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F.val.val x.val β r) ∧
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
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ))))) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 ∧
  ∀ d : ImmersedDisk K,
  ∃ R : ASDSetup.Raw.{u} d ν x.val,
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
    ASDReference.BoundaryNormalForm ν ell R.boundary ∧
    (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
      (R.boundary e).val x.val (β e) (r e)) ∧
    ASDReference.ReferenceExistenceGoal R.bundle R.metricData x.val R.boundary ∧
    ASDReference.JointReferenceExistenceGoal R.bundle ν x.val R.boundary ∧
    ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    R.order = 4 ∧ R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧
    (∃ F : ASDClosedGraph.TwoForm R.bundle,
      ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F ∧
      let P := ASDGeometry.Complement R.completion
      letI : MeasurableSpace P := borel P
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F
      (∫ q, c q ∂R.measure) = 4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
      (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν x.val := { R with order := order }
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
    ASDReference.BoundaryNormalForm ν ell T.boundary ∧
    (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
      (T.boundary e).val x.val (β e) (r e)) ∧
    ASDReference.ReferenceExistenceGoal T.bundle T.metricData x.val T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν x.val T.boundary ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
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
    (∀ Z : EndpointIndexContracts.TopologyData d,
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
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    let P := ASDGeometry.Complement T.completion
    letI : MeasurableSpace P := borel P
    let f : P → ℝ := ASDConfiguration.kappaDensity T.bundle T.metricData.metric T.reference
    Integrable f μ ∧
    (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    ∀ s : Set P, MeasurableSet s →
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
        ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
          4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
      (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 := classifiedBoundaryHasMeasuredAdmissionAndExactChargeOnEveryDisk.{u}

end KnotHolonomy.ProofExecution20261113.OriginalClassifiedBoundaryHasMeasuredAdmissionAndExactChargeOnEveryDisk
