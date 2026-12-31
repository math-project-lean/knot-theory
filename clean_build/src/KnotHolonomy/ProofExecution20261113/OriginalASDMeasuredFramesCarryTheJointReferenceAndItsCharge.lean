import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRetainsItsActualOrientedReference
import KnotHolonomy.ProofExecution20261113.OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge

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
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle _root_.Topology ENNReal BigOperators
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredFramesCarryTheJointReferenceAndItsCharge

universe u

private theorem references_of_geometry
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega) (h : R.GeometryConditions) :
    ASDReference.ReferenceExistenceGoal R.bundle R.metricData omega R.boundary ∧
    ASDReference.JointReferenceExistenceGoal R.bundle ν omega R.boundary := by
  constructor
  · exact ⟨R.normalReduction, R.cutoff, R.angularForm, R.ambientReference, R.reference,
      h.ambient_smooth, h.ambient_su2, h.parallelReduction, h.angular,
      h.normalReference, h.ends⟩
  · exact ⟨R.metricData, R.measure, R.normalReduction, R.cutoff, R.angularForm,
      R.ambientReference, R.reference, R.adjoint, R.nativeAdjoint, R.atlas,
      h.metric, h.volume, h.ambient_smooth, h.ambient_su2, h.parallelReduction,
      h.angular, h.normalReference, h.ends, h.atlasReduction, h.coverConnection⟩

private theorem equal_boundary_tests
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega) (hb : R.boundary = S.boundary) :
    (R.BoundaryIsFlat ↔ S.BoundaryIsFlat) ∧
    (EndpointIndexContracts.AbelianBoundary R ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (∀ ell : ℕ, ASDReference.BoundaryNormalForm ν ell R.boundary ↔
      ASDReference.BoundaryNormalForm ν ell S.boundary) := by
  unfold ASDSetup.Raw.BoundaryIsFlat EndpointIndexContracts.AbelianBoundary
  rw [hb]
  exact ⟨Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩

/-- At fixed order the same physical pair witnesses a translated defect.
No relation between the old and new chart configuration types is needed. -/
private theorem measured_defect
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (U : ASDSetup.Raw.{u} d ν omega)
    (weight : ASDGeometry.Complement U.completion → ℝ) (delta : Bool → ℝ) :
    let T := EndpointIndexContracts.withWeight U delta weight
    ∀ Z : EndpointIndexContracts.TopologyData d,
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
            Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l := by
  intro T Z
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl, Iff.rfl, Iff.rfl, ?_,
    fun _ _ => Iff.rfl⟩
  intro a j hindex r
  constructor
  · rintro ⟨i, k, l, hi, hpair, hr⟩
    refine ⟨i + j, k, l, (hindex i).mp hi, hpair, ?_⟩
    change r + (j : ℝ) = ((i + j : ℤ) : ℝ) - Z.bulk U k l
    rw [hr, Int.cast_add]
    ring
  · rintro ⟨i, k, l, hi, hpair, hr⟩
    have hi' : U.IndexRelation a (i - j) := by
      apply (hindex (i - j)).mpr
      rw [sub_add_cancel]
      exact hi
    refine ⟨i - j, k, l, hi', hpair, ?_⟩
    change r + (j : ℝ) = (i : ℝ) - Z.bulk U k l at hr
    rw [Int.cast_sub]
    linarith only [hr]

/-- The order update only changes the lower bound proof. Configuration and
solution spaces are compared at fixed order within the new chart system. -/
private theorem analytic_choices
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hg : R.GeometryConditions)
    (hp : ASDNormalConventions.PositiveNormalConvention R)
    (he : ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction)
    (hr : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R)
    (hb : R.boundary = S.boundary)
    (hm : R.measure = S.measure)
    (hi : ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference)
    (hk : ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference)
    (hμ : ∀ μ : ASDGeometry.VolumeMeasure R.completion,
      ASDGeometry.MetricVolumeCondition R.completion R.metricData.metric μ → μ = S.measure) :
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν omega := { R with order := order }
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
    T.boundary = S.boundary ∧ T.measure = S.measure ∧
    (T.BoundaryIsFlat ↔ S.BoundaryIsFlat) ∧
    (EndpointIndexContracts.AbelianBoundary T ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (∀ ell : ℕ, ASDReference.BoundaryNormalForm ν ell T.boundary ↔
      ASDReference.BoundaryNormalForm ν ell S.boundary) ∧
    ASDReference.ReferenceExistenceGoal T.bundle T.metricData omega T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν omega T.boundary ∧
    (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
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
      (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference := by
  intro order horder weight delta U T
  have hu : U.GeometryConditions :=
    ⟨horder, hg.metric, hg.volume, hg.ambient_smooth, hg.ambient_su2,
      hg.parallelReduction, hg.angular, hg.normalReference, hg.ends,
      hg.atlasReduction, hg.coverConnection⟩
  have ht : T.GeometryConditions :=
    ⟨horder, hu.metric, hu.volume, hu.ambient_smooth, hu.ambient_su2,
      hu.parallelReduction, hu.angular, hu.normalReference, hu.ends,
      hu.atlasReduction, hu.coverConnection⟩
  obtain ⟨hf, ha, hn⟩ := equal_boundary_tests S T hb
  obtain ⟨href, hjoint⟩ := references_of_geometry T ht
  refine ⟨hu, hp, he, hr, ht, hp, he, hr, rfl, rfl, rfl, hb, hm,
    hf, ha, hn, href, hjoint, hi, hk, rfl, rfl, fun _ _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => ⟨rfl, rfl⟩,
    measured_defect U weight delta, ?_⟩
  intro μ hvol
  have hsame : μ = T.measure := (hμ μ hvol).trans hm.symm
  rw [hsame]
  exact ⟨rfl, hi, hk⟩

/-- A single rechart serves every order and every pair of analytic weights.
The comparison across the two charts uses the concrete reference densities
and their actual metric volumes. -/
theorem measuredFramesCarryTheJointReferenceAndItsCharge :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    ∃ R : ASDSetup.Raw.{u} d ν omega,
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧
    R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
    R.delta = S.delta ∧ R.measure = S.measure ∧ R.cutoff = S.cutoff ∧
    (R.BoundaryIsFlat ↔ S.BoundaryIsFlat) ∧
    (EndpointIndexContracts.AbelianBoundary R ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (∀ ell : ℕ, ASDReference.BoundaryNormalForm ν ell R.boundary ↔
      ASDReference.BoundaryNormalForm ν ell S.boundary) ∧
    ASDReference.ReferenceExistenceGoal R.bundle R.metricData omega R.boundary ∧
    ASDReference.JointReferenceExistenceGoal R.bundle ν omega R.boundary ∧
    let P' := ASDGeometry.Complement R.completion
    letI : MeasurableSpace P' := borel P'
    let f' : P' → ℝ := ASDConfiguration.kappaDensity (G := R.completion) R.bundle R.metricData.metric R.reference
    let f : P' → ℝ := ASDConfiguration.kappaDensity (G := S.completion) S.bundle S.metricData.metric S.reference
    (∀ q : P', f' q = f q) ∧
    (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
    (∀ s : Set P',
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.restrict s) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.restrict s) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.restrict s) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.restrict s) S.reference ∧
      (∫ q in s, f' q ∂R.measure) = ∫ q in s, f q ∂S.measure) ∧
    (∀ ρ : P' → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.withDensity ρ) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.withDensity ρ) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.withDensity ρ) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.withDensity ρ) S.reference) ∧
    (∀ (s : Set P') (w : P' → ℝ),
      (IntegrableOn (fun q => w q * f' q) s R.measure ↔
        IntegrableOn (fun q => w q * f q) s S.measure) ∧
      (∫ q in s, w q * f' q ∂R.measure) = (∫ q in s, w q * f q ∂S.measure) ∧
      (∫ q in s, |w q * f' q| ∂R.measure) = ∫ q in s, |w q * f q| ∂S.measure) ∧
    (∃ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F' ∧
      let c : P' → ℝ := ASDClosedGraph.curvatureKappaDensity (G := S.completion) S.bundle S.metricData.metric F
      let c' : P' → ℝ := ASDClosedGraph.curvatureKappaDensity (G := R.completion) R.bundle R.metricData.metric F'
      (∀ q : P', c' q = c q) ∧
      (∫ q, c' q ∂R.measure) =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
      (∫ q, c q ∂S.measure) =
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν omega := { R with order := order }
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
    T.boundary = S.boundary ∧ T.measure = S.measure ∧
    (T.BoundaryIsFlat ↔ S.BoundaryIsFlat) ∧
    (EndpointIndexContracts.AbelianBoundary T ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (∀ ell : ℕ, ASDReference.BoundaryNormalForm ν ell T.boundary ↔
      ASDReference.BoundaryNormalForm ν ell S.boundary) ∧
    ASDReference.ReferenceExistenceGoal T.bundle T.metricData omega T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν omega T.boundary ∧
    (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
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
      (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference := by
  intro K d ν omega S hg hp he
  obtain ⟨R, hF, _hN, _hAdj, hGeometry, hPositive, hReduction, hReads, _hFlat,
    hb, ho, hw, hd, hm, hcut, hAtlas, _hSurfaceCharts, _hSurfaceOrientation, _hComplement,
    hNorm, hHerm, hReal, hTower, hTopology, hFiber, hComplex, hVector,
    _hDeterminant, _hOuter, _hInner, _hAmbientOrientation, _hNormalCharts,
    _hSurfaceMetrics, _hNormalConnections, _hProjection, _hAction, _hRange,
    _hReduced, _hAmbientValue, hReferenceValue, _hEtaValue, hMetricValue,
    hComplementOrientation, _hHodge, _hLocalLift, _hWeight⟩ :=
    OriginalASDMeasuredSourceRetainsItsActualOrientedReference.the_measured_source_retains_its_actual_oriented_reference
      S hg hp he
  obtain ⟨hf, ha, hn⟩ := equal_boundary_tests S R hb
  obtain ⟨href, hjoint⟩ := references_of_geometry R hGeometry
  refine ⟨R, hGeometry, hPositive, hReduction, hReads,
    hb, ho, hw, hd, hm, hcut, hf, ha, hn, href, hjoint, ?_⟩
  obtain ⟨hPoint, hi, hk, hs, hDensity, hTests, hEvery, hForms⟩ :=
    OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge.the_measured_raw_reference_retains_its_actual_charge
      S R hF hGeometry hm hAtlas hNorm hHerm hReal hTower hTopology hFiber hComplex
      hVector hReferenceValue hMetricValue hComplementOrientation
  refine ⟨hPoint, hi, hk, hs, hDensity, hTests, ?_, ?_⟩
  · obtain ⟨F, F', hFRep, hFRep', hAgree, hNew, hOld, _hTrace⟩ := hForms
    exact ⟨F, F', hFRep, hFRep', hAgree, hNew, hOld⟩
  · apply analytic_choices S R hGeometry hPositive hReduction hReads hb hm hi hk
    intro μ hμ
    exact (hEvery R.order R.delta R.weight μ hμ).1

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    ∃ R : ASDSetup.Raw.{u} d ν omega,
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧
    R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
    R.delta = S.delta ∧ R.measure = S.measure ∧ R.cutoff = S.cutoff ∧
    (R.BoundaryIsFlat ↔ S.BoundaryIsFlat) ∧
    (EndpointIndexContracts.AbelianBoundary R ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (∀ ell : ℕ, ASDReference.BoundaryNormalForm ν ell R.boundary ↔
      ASDReference.BoundaryNormalForm ν ell S.boundary) ∧
    ASDReference.ReferenceExistenceGoal R.bundle R.metricData omega R.boundary ∧
    ASDReference.JointReferenceExistenceGoal R.bundle ν omega R.boundary ∧
    let P' := ASDGeometry.Complement R.completion
    letI : MeasurableSpace P' := borel P'
    let f' : P' → ℝ := ASDConfiguration.kappaDensity (G := R.completion) R.bundle R.metricData.metric R.reference
    let f : P' → ℝ := ASDConfiguration.kappaDensity (G := S.completion) S.bundle S.metricData.metric S.reference
    (∀ q : P', f' q = f q) ∧
    (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
    (∀ s : Set P',
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.restrict s) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.restrict s) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.restrict s) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.restrict s) S.reference ∧
      (∫ q in s, f' q ∂R.measure) = ∫ q in s, f q ∂S.measure) ∧
    (∀ ρ : P' → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric
          (R.measure.withDensity ρ) R.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric
          (S.measure.withDensity ρ) S.reference) ∧
      ASDConfiguration.kappa R.bundle R.metricData.metric (R.measure.withDensity ρ) R.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric (S.measure.withDensity ρ) S.reference) ∧
    (∀ (s : Set P') (w : P' → ℝ),
      (IntegrableOn (fun q => w q * f' q) s R.measure ↔
        IntegrableOn (fun q => w q * f q) s S.measure) ∧
      (∫ q in s, w q * f' q ∂R.measure) = (∫ q in s, w q * f q ∂S.measure) ∧
      (∫ q in s, |w q * f' q| ∂R.measure) = ∫ q in s, |w q * f q| ∂S.measure) ∧
    (∃ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F' ∧
      let c : P' → ℝ := ASDClosedGraph.curvatureKappaDensity (G := S.completion) S.bundle S.metricData.metric F
      let c' : P' → ℝ := ASDClosedGraph.curvatureKappaDensity (G := R.completion) R.bundle R.metricData.metric F'
      (∀ q : P', c' q = c q) ∧
      (∫ q, c' q ∂R.measure) =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
      (∫ q, c q ∂S.measure) =
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν omega := { R with order := order }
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
    T.boundary = S.boundary ∧ T.measure = S.measure ∧
    (T.BoundaryIsFlat ↔ S.BoundaryIsFlat) ∧
    (EndpointIndexContracts.AbelianBoundary T ↔ EndpointIndexContracts.AbelianBoundary S) ∧
    (∀ ell : ℕ, ASDReference.BoundaryNormalForm ν ell T.boundary ↔
      ASDReference.BoundaryNormalForm ν ell S.boundary) ∧
    ASDReference.ReferenceExistenceGoal T.bundle T.metricData omega T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν omega T.boundary ∧
    (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ↔
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference ∧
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
      (ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ↔
        ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference) ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference := measuredFramesCarryTheJointReferenceAndItsCharge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredFramesCarryTheJointReferenceAndItsCharge
