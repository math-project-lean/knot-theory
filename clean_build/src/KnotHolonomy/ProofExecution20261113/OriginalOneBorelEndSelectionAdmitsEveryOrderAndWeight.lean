import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceGeometryHasItsMeasuredEndAdmission
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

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

open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
  (ActualFlatNormalConvention ActualFlatReferenceInputs)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBorelEndSelectionAdmitsEveryOrderAndWeight

universe u

private theorem measured_admission_on_the_given_raw
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega)
    (hν : 0 < ν) (hg : R.GeometryConditions)
    (hp : ASDNormalConventions.PositiveNormalConvention R)
    (ha : EndpointIndexContracts.AbelianBoundary R)
    (hf : ActualSourceFrameReads R)
    (he : EndFrameMeasurable R)
    (hr : ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction) :
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ActualFlatNormalConvention R ∧
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
    ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
    ActualFlatReferenceInputs R ∧
    R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
    IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) := by
  have hflat : R.BoundaryIsFlat := fun side => (ha side).1
  have hNormal : ActualFlatNormalConvention R := hp
  have hMeasured : Measured R := ⟨hf, he⟩
  have hReference : ActualFlatReferenceInputs R := ⟨hNormal, hflat, hf⟩
  obtain ⟨hAdm, hComparison, hOpen⟩ :=
    OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers.the_same_original_measured_raw_admits_its_domain_gauge_and_quotient
      R hν hg hp hflat hf he
  exact ⟨hg, hp, hNormal, hr, ha, hflat, hf, he, hMeasured, hReference,
    hAdm, hComparison, hOpen⟩

/-- The index shift at fixed order uses the physical pair on the same
selected end bundle. No configuration on the former end bundle is used. -/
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

/-- Keep both analytic setups at the chosen order. The nonlinear slots
use unit weight even when the deformation and its targets use weight. -/
private theorem admitted_analytic_choices
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega)
    (hν : 0 < ν) (hg : R.GeometryConditions)
    (hp : ASDNormalConventions.PositiveNormalConvention R)
    (ha : EndpointIndexContracts.AbelianBoundary R)
    (hf : ActualSourceFrameReads R)
    (he : EndFrameMeasurable R)
    (hr : ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction) :
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν omega := { R with order := order }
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
            Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) := by
  intro order horder weight delta U T
  have hu : U.GeometryConditions :=
    ⟨horder, hg.metric, hg.volume, hg.ambient_smooth, hg.ambient_su2,
      hg.parallelReduction, hg.angular, hg.normalReference, hg.ends,
      hg.atlasReduction, hg.coverConnection⟩
  have ht : T.GeometryConditions :=
    ⟨horder, hu.metric, hu.volume, hu.ambient_smooth, hu.ambient_su2,
      hu.parallelReduction, hu.angular, hu.normalReference, hu.ends,
      hu.atlasReduction, hu.coverConnection⟩
  obtain ⟨gu, pu, nu, ru, au, fu, su, eu, mu, bu, admU, cmpU, openU⟩ :=
    measured_admission_on_the_given_raw U hν hu hp ha hf he hr
  obtain ⟨gt, pt, nt, rt, at', ft, st, et, mt, bt, admT, cmpT, openT⟩ :=
    measured_admission_on_the_given_raw T hν ht hp ha hf he hr
  have hDomain := admT.domain_gauge
  have hPDE := admT.unperturbed
  exact ⟨gu, pu, nu, ru, au, fu, su, eu, mu, bu, admU, cmpU, openU,
    gt, pt, nt, rt, at', ft, st, et, mt, bt, admT, cmpT, openT,
    hPDE.extension, hPDE.weakPDE, hDomain.configuration, hDomain.equation,
    hDomain.deformation, hDomain.scalarTarget, hDomain.selfDualTarget,
    hDomain.gauge_maximal, hDomain.gauge_faithful, hDomain.gauge_group,
    hDomain.gauge_action, hDomain.original_orbits, hPDE.invariant,
    rfl, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => ⟨rfl, rfl⟩, measured_defect U weight delta⟩

/-- Choose the end coordinates once, before quantifying over orders and
weights. The unweighted extension and PDE remain on the source adjoint. -/
theorem oneBorelEndSelectionAdmitsEveryOrderAndWeight :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    0 < ν → S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    EndpointIndexContracts.AbelianBoundary S → ActualSourceFrameReads S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
      (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{u} d ν omega := { S with endGeometry := H, nativeEnd := D }
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ActualFlatNormalConvention R ∧
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
    ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
    ActualFlatReferenceInputs R ∧
    R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
    IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
    ASDClosedGraph.WellPosedExtensionGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) ∧
    ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν omega := { R with order := order }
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
            Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) := by
  intro K d ν omega S hν hg hp ha hf hr
  obtain ⟨H, D, he, hAdm, hComparison, hOpen, hExtension, hPDE⟩ :=
    OriginalASDSourceGeometryHasItsMeasuredEndAdmission.the_same_source_geometry_has_admission_after_borel_end_selection
      S hν hg hp ha hf
  let R : ASDSetup.Raw.{u} d ν omega := { S with endGeometry := H, nativeEnd := D }
  have hPreserve :=
    OriginalASDEndSelectionPreservesItsEndpointValues.the_same_original_endpoint_values_survive_an_end_only_selection
      S H D S.delta S.weight
  have hGeometry : R.GeometryConditions := hPreserve.1.mpr hg
  have hPositive : ASDNormalConventions.PositiveNormalConvention R :=
    hPreserve.2.1.mpr hp
  have hAbelian : EndpointIndexContracts.AbelianBoundary R :=
    hPreserve.2.2.1.mpr ha
  have hFlat : R.BoundaryIsFlat := fun side => (hAbelian side).1
  have hNormal : ActualFlatNormalConvention R := hPositive
  have hReads : ActualSourceFrameReads R := hf
  have hMeasured : Measured R := ⟨hReads, he⟩
  have hReference : ActualFlatReferenceInputs R := ⟨hNormal, hFlat, hReads⟩
  exact ⟨H, D, hGeometry, hPositive, hNormal, hr, hAbelian, hFlat,
    hReads, he, hMeasured, hReference, hAdm, hComparison, hOpen, hExtension, hPDE,
    admitted_analytic_choices R hν hGeometry hPositive hAbelian hReads he hr⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    0 < ν → S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    EndpointIndexContracts.AbelianBoundary S → ActualSourceFrameReads S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
      (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{u} d ν omega := { S with endGeometry := H, nativeEnd := D }
    R.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention R ∧
    ActualFlatNormalConvention R ∧
    ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
    EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
    ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
    ActualFlatReferenceInputs R ∧
    R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
    IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
    ASDClosedGraph.WellPosedExtensionGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) ∧
    ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
    let U : ASDSetup.Raw.{u} d ν omega := { R with order := order }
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
            Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) := oneBorelEndSelectionAdmitsEveryOrderAndWeight.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBorelEndSelectionAdmitsEveryOrderAndWeight
