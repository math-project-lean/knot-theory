import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredFramesCarryTheJointReferenceAndItsCharge
import KnotHolonomy.ProofExecution20261113.OriginalOneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder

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

open OriginalOneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder
open OriginalASDMeasuredFramesCarryTheJointReferenceAndItsCharge

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSpectralBoundarySuppliesChargedMeasuredFramesOnEveryDisk

universe u

private theorem actual_native_collars
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega)
    (bd : ASDReference.BoundaryConnections (K := K))
    (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ)
    (hb : R.boundary = bd)
    (hc : ∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
      (bd e).val omega (β e) (r e)) :
    ∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
      (R.boundary e).val omega (β e) (r e) := by
  rw [hb]
  exact hc

/-- The charge and its integer rescaling add across any measurable cut of
the actual complement. Integrability holds separately on the two pieces. -/
private theorem split_reference_charge
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (T : ASDSetup.Raw.{u} d ν omega) (ell : ℕ)
    (μ : ASDGeometry.VolumeMeasure T.completion)
    (hi : ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference)
    (hk : ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)
    (hn : (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2) :
    let P := ASDGeometry.Complement T.completion
    letI : MeasurableSpace P := borel P
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := T.completion) T.bundle T.metricData.metric T.reference
    Integrable f μ ∧
    (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
    (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    ∀ s : Set P, MeasurableSet s →
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
        ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
          4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
      (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 := by
  let P := ASDGeometry.Complement T.completion
  let _ : MeasurableSpace P := borel P
  let f : P → ℝ := ASDConfiguration.kappaDensity (G := T.completion) T.bundle T.metricData.metric T.reference
  have hint : Integrable f μ := hi
  have htotal : (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 := hk
  refine ⟨hint, htotal, hn, ?_⟩
  intro s hs
  have hsum := MeasureTheory.integral_add_compl hs hint
  have hsInt : IntegrableOn f s μ := hint.integrableOn
  have hcInt : IntegrableOn f sᶜ μ := hint.integrableOn
  exact ⟨hsInt, hcInt, hsum.trans htotal,
    (congrArg (fun z : ℝ => (ν : ℝ) ^ 2 * z) hsum).trans hn⟩

private theorem charge_for_the_metric_volume
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (T : ASDSetup.Raw.{u} d ν omega) (ell : ℕ)
    (hi : ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference)
    (hk : ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)
    (hn : (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2)
    (hu : ∀ μ : ASDGeometry.VolumeMeasure T.completion,
      ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ → μ = T.measure) :
    ∀ μ : ASDGeometry.VolumeMeasure T.completion,
    ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
    μ = T.measure ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    let P := ASDGeometry.Complement T.completion
    letI : MeasurableSpace P := borel P
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := T.completion) T.bundle T.metricData.metric T.reference
    Integrable f μ ∧
    (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
    (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    ∀ s : Set P, MeasurableSet s →
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
        ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
          4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
      (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 := by
  intro μ hμ
  have heq := hu μ hμ
  subst μ
  exact ⟨rfl, hi, hk, hn, split_reference_charge T ell T.measure hi hk hn⟩

/-- Both real periods and both literal ends precede the choice of disk.
Each disk has one reference with measurable frames, including its actual
curvature integral at all orders and all metric volume representatives. -/
theorem oneSpectralBoundarySuppliesChargedMeasuredFramesOnEveryDisk :
∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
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
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧
    R.boundary = bd ∧ R.BoundaryIsFlat ∧ EndpointIndexContracts.AbelianBoundary R ∧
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
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity (G := R.completion) R.bundle R.metricData.metric F
      (∫ q, c q ∂R.measure) = 4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
      (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν x.val := { R with order := order }
    let T := EndpointIndexContracts.withWeight U delta weight
    U.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention U ∧
    ASDCharacteristicNumbers.ReductionEndCondition U.bundle U.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads U ∧
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads T ∧
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    T.boundary = bd ∧ T.measure = R.measure ∧
    T.BoundaryIsFlat ∧ EndpointIndexContracts.AbelianBoundary T ∧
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
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := T.completion) T.bundle T.metricData.metric T.reference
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
  obtain ⟨B, hB, hN, hDiag, hI, hFlat, β, r, hβ, hOut, hIn, hDisks⟩ :=
    oneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder.{u} m hm x hx ν ell hν hc
  refine ⟨B, hB, hN, hDiag, hI, hFlat, β, r, hβ, hOut, hIn, ?_⟩
  intro d
  obtain ⟨S, hg, hp, he, hb, hf, ha, _hj, hi, hk, hn, ho, hw, hd, _hRaw⟩ := hDisks d
  obtain ⟨R, hG, hP, hE, hReads, hBd, hOrder, hWeight, hDelta, hMeasure, _hCut,
    hF, hA, hNormal, hRef, hJoint, _hPoint, hInt, hCharge, _hRestrict, _hDensity,
    _hTests, hForms, hAll⟩ :=
    measuredFramesCarryTheJointReferenceAndItsCharge S hg hp he
  have hNative : ASDReference.BoundaryNormalForm ν ell S.boundary := by
    rw [hb]
    exact hN
  have hScaled : (ν : ℝ) ^ 2 *
      ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 :=
    (congrArg (fun z : ℝ => (ν : ℝ) ^ 2 * z) hCharge).trans hn
  refine ⟨R, hG, hP, hE, hReads, hBd.trans hb, hF.mpr hf, hA.mpr ha,
    (hNormal ell).mpr hNative,
    actual_native_collars R _ β r (hBd.trans hb) (fun e => (hβ e).2.2.2),
    hRef, hJoint, hInt.mpr hi, hCharge.trans hk,
    hScaled, hOrder.trans ho, hWeight.trans hw, hDelta.trans hd, ?_, ?_⟩
  · obtain ⟨_F, F', _hRep, hRep', _hAgree, hRealized, _hOld⟩ := hForms
    exact ⟨F', hRep', hRealized.trans hk,
      (congrArg (fun z : ℝ => (ν : ℝ) ^ 2 * z) hRealized).trans hn⟩
  · intro order horder weight delta U T
    obtain ⟨hUG, hUP, hUE, hUR, hTG, hTP, hTE, hTR, hTo, hTw, hTd, hTb, hTm,
      hTf, hTa, hTn, hTref, hTjoint, hTi, hTk, hTC, hTS, hEq, hRed, hSpaces,
      hPhys, hVol⟩ := hAll order horder weight delta
    have hTscaled : (ν : ℝ) ^ 2 *
        ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 :=
      (congrArg (fun z : ℝ => (ν : ℝ) ^ 2 * z) hTk).trans hn
    refine ⟨hUG, hUP, hUE, hUR, hTG, hTP, hTE, hTR, hTo, hTw, hTd,
      hTb.trans hb, hTm.trans hMeasure.symm, hTf.mpr hf, hTa.mpr ha,
      (hTn ell).mpr hNative,
      actual_native_collars T _ β r (hTb.trans hb) (fun e => (hβ e).2.2.2),
      hTref, hTjoint, hTi.mpr hi, hTk.trans hk,
      hTscaled, hTC, hTS, hEq, hRed, hSpaces, hPhys, ?_⟩
    exact charge_for_the_metric_volume T ell (hTi.mpr hi) (hTk.trans hk) hTscaled
      (fun μ hμ => (hVol μ hμ).1)

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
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
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧
    R.boundary = bd ∧ R.BoundaryIsFlat ∧ EndpointIndexContracts.AbelianBoundary R ∧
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
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity (G := R.completion) R.bundle R.metricData.metric F
      (∫ q, c q ∂R.measure) = 4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
      (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν x.val := { R with order := order }
    let T := EndpointIndexContracts.withWeight U delta weight
    U.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention U ∧
    ASDCharacteristicNumbers.ReductionEndCondition U.bundle U.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads U ∧
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads T ∧
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    T.boundary = bd ∧ T.measure = R.measure ∧
    T.BoundaryIsFlat ∧ EndpointIndexContracts.AbelianBoundary T ∧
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
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := T.completion) T.bundle T.metricData.metric T.reference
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
        4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 := oneSpectralBoundarySuppliesChargedMeasuredFramesOnEveryDisk.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSpectralBoundarySuppliesChargedMeasuredFramesOnEveryDisk
