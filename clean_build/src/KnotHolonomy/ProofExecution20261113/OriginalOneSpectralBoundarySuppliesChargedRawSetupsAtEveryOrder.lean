import KnotHolonomy.ProofExecution20261113.OriginalTheSpectralDiagonalReferenceRealizesItsExactDiskCharge
import KnotHolonomy.ProofExecution20261113.OriginalBothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk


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
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDSectors
open ASDAdjoint AdjointUnitaryConjugation
open TrivialFramedSU2Bundle TrivialNormalReduction
open OriginalPrescribedCutoffMatchesBothEntireEnds
open OriginalOneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds
open OriginalOneMetricTubeCarriesTheActualReducedAtlasAndEveryAngularCutoff
open OriginalOneReducedAtlasAndBothPrescribedEndsShareTheSameSmoothReplacement
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

open OriginalOneReducedAtlasCarriesTheActualDiagonalReferenceAndItsKappaIntegral
open OriginalTheDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts

open OriginalBothPrescribedEndsShareOneJointReferenceAndItsActualCurvatureIntegral
open OriginalTheCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup

open OriginalTheSpectralDiagonalReferenceRealizesItsExactDiskCharge
open OriginalBothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder

universe u

set_option maxHeartbeats 350000 in
private theorem defect_translation (r bulk : ℝ) (i j : ℤ) :
    (r = (i : ℝ) - bulk → r + (j : ℝ) = ((i + j : ℤ) : ℝ) - bulk) ∧
    (r + (j : ℝ) = (i : ℝ) - bulk → r = ((i - j : ℤ) : ℝ) - bulk) := by
  rw [Int.cast_add, Int.cast_sub]
  constructor <;> intro h <;> linarith only [h]

set_option maxHeartbeats 350000 in
/-- Changing the weight carries the actual defect along any proved
translation of the completed index. The same two physical numbers work
in both directions, without choosing a new curvature representative. -/
private theorem reweight_defect
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega)
    (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ)
    (Z : EndpointIndexContracts.TopologyData d) :
    let T := EndpointIndexContracts.withWeight R delta weight
    ∀ (a : R.Configuration) (j : ℤ),
      (∀ i : ℤ, R.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
      ∀ r : ℝ, Z.DefectRelation R a r ↔ Z.DefectRelation T a (r + (j : ℝ)) := by
  intro T a j hindex r
  constructor
  · rintro ⟨i, k, l, hi, hphys, hr⟩
    refine ⟨i + j, k, l, (hindex i).mp hi, hphys, ?_⟩
    exact (defect_translation r (Z.bulk R k l) i j).1 hr
  · rintro ⟨i, k, l, hi, hphys, hr⟩
    have hback : R.IndexRelation a (i - j) := by
      apply (hindex (i - j)).mpr
      rw [sub_add_cancel]
      exact hi
    refine ⟨i - j, k, l, hback, hphys, ?_⟩
    exact (defect_translation r (Z.bulk R k l) i j).2 hr

set_option maxHeartbeats 350000 in
/-- For fixed order only the deformation domain sees the analytic weight.
In particular the index in the defect relation is still the weighted index. -/
private theorem reweight_physical_numbers
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega)
    (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ) :
    let T := EndpointIndexContracts.withWeight R delta weight
    (∀ a b : R.Configuration, T.Equivalent a b ↔ R.Equivalent a b) ∧
    (∀ a : R.Configuration, T.Reducible a ↔ R.Reducible a) ∧
    ∀ Z : EndpointIndexContracts.TopologyData d,
      (∀ (a : R.Configuration) (k l : ℝ),
        Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation R a k l) ∧
      (∀ k l : ℝ, Z.bulk T k l = Z.bulk R k l) ∧
      ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
        (∀ a : R.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation R a.val k l)) ∧
      ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂) ↔
        (∀ (a : R.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation R a k₁ l₁ → Z.PhysicalNumbersRelation R a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂)) ∧
      (∀ (a : R.Configuration) (j : ℤ),
        (∀ i : ℤ, R.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
        ∀ r : ℝ, Z.DefectRelation R a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
      ∀ (a : R.Configuration) (r : ℝ),
        Z.DefectRelation T a r ↔
          ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
            Z.PhysicalNumbersRelation R a k l ∧ r = (i : ℝ) - Z.bulk R k l := by
  intro T
  refine ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩
  intro Z
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl, Iff.rfl, Iff.rfl,
    reweight_defect R weight delta Z, ?_⟩
  intro a r
  exact Iff.rfl

set_option maxHeartbeats 350000 in
/-- Geometry persists because only its order bound needs a new proof. -/
private theorem change_order_and_weight
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hg : S.GeometryConditions)
    (order : ℕ) (horder : 4 ≤ order)
    (weight : ASDGeometry.Complement S.completion → ℝ) (delta : Bool → ℝ) :
    let R : ASDSetup.Raw.{u} d ν omega := { S with order := order }
    let T := EndpointIndexContracts.withWeight R delta weight
    T.GeometryConditions := by
  intro R T
  exact ⟨horder, hg.metric, hg.volume, hg.ambient_smooth, hg.ambient_su2,
    hg.parallelReduction, hg.angular, hg.normalReference, hg.ends, hg.atlasReduction,
    hg.coverConnection⟩

set_option maxHeartbeats 350000 in
/-- The raw setup is inferred from the geometric proof for the supplied
atlas. This step does not reconstruct any of its native bundle instances. -/
private theorem discharge_for_actual_raw
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (ell : ℕ) (bd : ASDReference.BoundaryConnections (K := K))
    {S : ASDSetup.Raw.{u} d ν omega}
    (hg : S.GeometryConditions)
    (hn : ASDNormalConventions.PositiveNormalConvention S)
    (hr : ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction)
    (hf : S.BoundaryIsFlat)
    (he : S.boundary = bd)
    (ha : EndpointIndexContracts.AbelianBoundary S)
    (hN : ASDReference.BoundaryNormalForm ν ell S.boundary)
    (hj : ASDReference.JointReferenceExistenceGoal S.bundle ν omega S.boundary)
    (ho : S.order = 4) (hw : S.weight = (fun _ => 1)) (hd : S.delta = (fun _ => 0))
    (hi : ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference)
    (hk : ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2)
    (hkν : (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2)
    (hv : ∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' S.reference ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric μ' S.reference =
        4 * (positiveDoublePointCount d : ℝ) * omega ^ 2) :
  ∃ S : ASDSetup.Raw.{u} d ν omega,
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.boundary = bd ∧
    S.BoundaryIsFlat ∧
    EndpointIndexContracts.AbelianBoundary S ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν omega S.boundary ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    S.order = 4 ∧ S.weight = (fun _ => 1) ∧ S.delta = (fun _ => 0) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement S.completion → ℝ) (delta : Bool → ℝ),
    let R : ASDSetup.Raw.{u} d ν omega := { S with order := order }
    let T := EndpointIndexContracts.withWeight R delta weight
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    T.boundary = bd ∧
    T.BoundaryIsFlat ∧
    EndpointIndexContracts.AbelianBoundary T ∧
    ASDReference.BoundaryNormalForm ν ell T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν omega T.boundary ∧
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 ∧
    (∀ μ' : ASDGeometry.VolumeMeasure T.completion,
      ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ' →
      μ' = T.measure ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ' T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric μ' T.reference =
        4 * (positiveDoublePointCount d : ℝ) * omega ^ 2) ∧
    (∀ a b : R.Configuration, T.Equivalent a b ↔ R.Equivalent a b) ∧
    (∀ a : R.Configuration, T.Reducible a ↔ R.Reducible a) ∧
    ∀ Z : EndpointIndexContracts.TopologyData d,
      (∀ (a : R.Configuration) (k l : ℝ),
        Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation R a k l) ∧
      (∀ k l : ℝ, Z.bulk T k l = Z.bulk R k l) ∧
      ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
        (∀ a : R.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation R a.val k l)) ∧
      ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂) ↔
        (∀ (a : R.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation R a k₁ l₁ → Z.PhysicalNumbersRelation R a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂)) ∧
      (∀ (a : R.Configuration) (j : ℤ),
        (∀ i : ℤ, R.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
        ∀ r : ℝ, Z.DefectRelation R a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
      ∀ (a : R.Configuration) (r : ℝ),
        Z.DefectRelation T a r ↔
          ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
            Z.PhysicalNumbersRelation R a k l ∧ r = (i : ℝ) - Z.bulk R k l := by
  refine ⟨S, hg, hn, hr, he, hf, ha, hj, hi, hk, hkν, ho, hw, hd, ?_⟩
  intro order horder weight delta R T
  exact ⟨change_order_and_weight S hg order horder weight delta,
    hn, hr, he, hf, ha, hN, hj, rfl, rfl, rfl, hi, hk, hv,
    reweight_physical_numbers R weight delta⟩

set_option maxHeartbeats 350000 in
/-- Consume the charge theorem at order four. The coordinates of its axis
calculation and witnesses of the disk atlas do not enter the result. -/
private theorem fixed_charge_on_disk :
∀ (m : ℕ) (_hm : 2 ≤ m) (xSpec : ParameterInterval m), xSpec ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * xSpec.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G),
    let T := ⋃ t, (D' t).chart.target
    ∀ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T,hT⟩
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (s δ ρ : ℝ) (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    0 < δ → δ < ρ / 2 →
    IsOpen V → closure V ⊆ O δ →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t, IsOpen (W t)) →
    (∀ t, ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t)) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ r : ℝ, 0 < r → ((D' t).chart w ∈ O r ↔ normalRadius w < r))) →
    (∀ t, ContDiff ℝ ∞ (A t)) →
    let baseForm := fun (t : Completion.Surface d) (y : Model 2) =>
      (b₀ (L₀ t y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    (∀ t, ContDiffOn ℝ ∞ (baseForm t) (W t)) →
    (∀ r : ℝ, 0 ≤ r → r ≤ ρ / 2 → χ r = 1) →
    (∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D' t) x hx hn)
        (normalChartVector G (D' t) x hx hn v) =
      χ (normalRadius x) *
        (ASDGeometry.angularCoefficient x v + A t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (Aref : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η α xSpec.val bd ηe bEnd Abar Aref →
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  range (Completion.surfaceMap d) ⊆ V →
  δ < s / 2 →
  (∀ a : ℝ, 0 < a → a < s / 2 → O a ⊆ T) →
    ∀ (atlas : ASDAdjoint.OrbifoldAtlas E ν xSpec.val)
      (g : SmoothMetric (n := 4) (ASDGeometry.Complement G))
      (g₀ : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
    let D : ASDGeometry.MetricData G := ⟨g, D', g₀, A⟩
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    let S : ASDSetup.Raw.{u} d ν xSpec.val :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, 4, (fun _ => 1), (fun _ => 0), R, χ, η, Abar, bd⟩
    S.GeometryConditions → S.BoundaryIsFlat →
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    (∀ t, ASDNormalConventions.PositiveNormalChartCondition G (D' t)) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    ∀ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ))
      (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    per true = -(xSpec.val * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * xSpec.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' S.reference ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric μ' S.reference =
        4 * (positiveDoublePointCount d : ℝ) * xSpec.val ^ 2) := by
  intro m hm x hx ν ell hν hc K d G E D' T hT hsurf U R
    W L₀ P O s a ρ V b₀ α A χ η ha har hop hcl hplate hα
    hW hcharts hsrc hrad hA baseForm hactual hone hlocal
    bd ηe bEnd Abar Aref href hs hwindow hidem hbase hread hinc has hcover
    atlas g b D μ J Dref H DE S hg hf hpos hconn β Fs hβ hspatial hb hfull period per hp hz
  have h :=
    theSpectralDiagonalReferenceRealizesItsExactDiskCharge.{u}
      m hm x hx ν ell hν hc d D' hT hsurf W L₀ P O s a ρ V b₀ α A χ η
      ha har hop hcl hplate hα hW hcharts hsrc hrad hA hactual hone hlocal
      bd ηe bEnd Abar Aref href hs hwindow hidem hbase hread hinc has hcover
      atlas g b 4 (fun _ => 1) (fun _ => 0) hg hf hpos hconn β Fs
      hβ hspatial hb hfull hp hz
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

set_option maxHeartbeats 350000 in
/-- Both ends and their periods are chosen once. For each disk the underlying
geometric data and the reference charge are fixed before choosing the analytic
order or either weight. -/
theorem oneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder :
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
  ∃ S : ASDSetup.Raw.{u} d ν x.val,
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.boundary = bd ∧
    S.BoundaryIsFlat ∧
    EndpointIndexContracts.AbelianBoundary S ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν x.val S.boundary ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    S.order = 4 ∧ S.weight = (fun _ => 1) ∧ S.delta = (fun _ => 0) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement S.completion → ℝ) (delta : Bool → ℝ),
    let R : ASDSetup.Raw.{u} d ν x.val := { S with order := order }
    let T := EndpointIndexContracts.withWeight R delta weight
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    T.boundary = bd ∧
    T.BoundaryIsFlat ∧
    EndpointIndexContracts.AbelianBoundary T ∧
    ASDReference.BoundaryNormalForm ν ell T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν x.val T.boundary ∧
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (∀ μ' : ASDGeometry.VolumeMeasure T.completion,
      ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ' →
      μ' = T.measure ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ' T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric μ' T.reference =
        4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2) ∧
    (∀ a b : R.Configuration, T.Equivalent a b ↔ R.Equivalent a b) ∧
    (∀ a : R.Configuration, T.Reducible a ↔ R.Reducible a) ∧
    ∀ Z : EndpointIndexContracts.TopologyData d,
      (∀ (a : R.Configuration) (k l : ℝ),
        Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation R a k l) ∧
      (∀ k l : ℝ, Z.bulk T k l = Z.bulk R k l) ∧
      ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
        (∀ a : R.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation R a.val k l)) ∧
      ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂) ↔
        (∀ (a : R.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation R a k₁ l₁ → Z.PhysicalNumbersRelation R a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂)) ∧
      (∀ (a : R.Configuration) (j : ℤ),
        (∀ i : ℤ, R.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
        ∀ r : ℝ, Z.DefectRelation R a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
      ∀ (a : R.Configuration) (r : ℝ),
        Z.DefectRelation T a r ↔
          ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
            Z.PhysicalNumbersRelation R a k l ∧ r = (i : ℝ) - Z.bulk R k l := by
  intro m hm x hx ν ell hν hc K
  refine Exists.elim (bothPrescribedEndsAdmitTheSamePositiveNormalRawSetupOnEachDisk.{u}
    m hm x hx ν ell hν hc) (fun B ends => ?_)
  let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
  have hN := ends.2.1
  have hdiag := ends.2.2.1
  refine Exists.elim ends.2.2.2.2.2 (fun β radii => ?_)
  refine Exists.elim radii (fun r collars => ?_)
  have hβ := collars.1
  have hp := collars.2.1
  have hz := collars.2.2.1
  refine ⟨B, ends.1, hN, hdiag, ends.2.2.2.1, ends.2.2.2.2.1, β, r, hβ, hp, hz, ?_⟩
  intro d
  have disk := collars.2.2.2 d
  refine Exists.elim disk.2 (fun W afterW => ?_)
  refine Exists.elim afterW (fun b afterb => ?_)
  refine Exists.elim afterb (fun A afterA => ?_)
  have hchartConnection := afterA.1
  have hW := afterA.2.1
  refine Exists.elim afterA.2.2 (fun s afters => ?_)
  have hs := afters.1
  refine Exists.elim afters.2.2 (fun g afterg => ?_)
  refine Exists.elim afterg (fun D' afterD' => ?_)
  have hpos := afterD'.1
  refine Exists.elim afterD'.2.2.2 (fun P afterP => ?_)
  refine Exists.elim afterP (fun O afterO => ?_)
  refine Exists.elim afterO (fun L₀ afterL₀ => ?_)
  have hread := afterL₀.2.1
  have hcharts := afterL₀.2.2.1
  have hproj := afterL₀.2.2.2.1
  have hbase := afterL₀.2.2.2.2.1
  have rest_hbase := afterL₀.2.2.2.2.2
  have hsrc := rest_hbase.1
  have hrad := rest_hbase.2.1
  refine Exists.elim rest_hbase.2.2 (fun hT afterhT => ?_)
  refine Exists.elim afterhT (fun hsurf afterhsurf => ?_)
  refine Exists.elim afterhsurf.2.2 (fun U afterU => ?_)
  refine Exists.elim afterU (fun F afterF => ?_)
  refine Exists.elim afterF (fun I afterI => ?_)
  have rest_hRead := afterI.2.2.2.2.2
  have rest_hInvDeck := rest_hRead.2.2.2.2.2
  refine Exists.elim rest_hInvDeck.2 (fun atlas afteratlas => ?_)
  have rest_hRed := afteratlas.2.2.2.2.2
  refine Exists.elim rest_hRed (fun ρ afterρ => ?_)
  refine Exists.elim afterρ.2.2.2.2 (fun χ afterχ => ?_)
  refine Exists.elim afterχ (fun η afterη => ?_)
  have hone := afterη.2.2.1
  have rest_hzero := afterη.2.2.2.2.2
  have hlocal := rest_hzero.2.1
  refine Exists.elim rest_hzero.2.2.2.2 (fun ηe afterηe => ?_)
  refine Exists.elim afterηe (fun bEnd afterbEnd => ?_)
  refine Exists.elim afterbEnd (fun Fs afterFs => ?_)
  have hspatial := afterFs.1
  refine Exists.elim afterFs.2.2.2 (fun b₀ afterb₀ => ?_)
  have hb := afterb₀.1
  have hfull := afterb₀.2.1
  refine Exists.elim afterb₀.2.2.2 (fun a aftera => ?_)
  have ha := aftera.1
  have has := aftera.2.1
  have har := aftera.2.2.1
  have rest_hcompat := aftera.2.2.2.2.2
  refine Exists.elim rest_hcompat (fun ψ afterψ => ?_)
  refine Exists.elim afterψ (fun α afterα => ?_)
  refine Exists.elim afterα (fun V afterV => ?_)
  have hop := afterV.2.2.2.1
  have hinc := afterV.2.2.2.2.1
  have rest_hinc := afterV.2.2.2.2.2
  have hcl := rest_hinc.1
  have hα := rest_hinc.2.2.1
  have hplateau := rest_hinc.2.2.2.2.1
  have rest_hplateau := rest_hinc.2.2.2.2.2
  have hactual := rest_hplateau.2.2.2.1
  refine Exists.elim rest_hplateau.2.2.2.2 (fun Abar afterAbar => ?_)
  refine Exists.elim afterAbar (fun Aref afterAref => ?_)
  have href := afterAref.1
  have hjoint := afterAref.2.2.2.1
  have rest_hsm := afterAref.2.2.2.2.2
  have rest_hμ := rest_hsm.2.2.2.2.2
  have rest_hJ := rest_hμ.2.2.2.2.2
  have hraw := rest_hJ.2.2.2.2
  -- Use the identical order and constant weights on both parent applications.
  -- The first projection fixes S, including every chart and connection.
  have raw := hraw 4 (le_refl 4) (fun _ => 1) (fun _ => 0)
  have hg := raw.1
  have hf := raw.2.2.2.1
  have charge :=
    fixed_charge_on_disk.{u}
      m hm x hx ν ell hν hc d D' hT hsurf W L₀ P O s a ρ V b₀ α A χ η
      ha har hop hcl (fun y hy => (hplateau y hy).2) hα
      (fun t => (hW t).1) (fun t => (hcharts t).2.1)
      hsrc hrad (fun t => (hW t).2.2.2) (fun t => (hactual t).1) hone hlocal
      bd ηe bEnd Abar Aref href hs
      (fun t => ⟨(hW t).2.1, (hW t).2.2.1⟩)
      (fun z hz₀ hz₁ => (hproj z hz₀ hz₁).2.1) hbase hread hinc has
      (fun z hz₀ hz₁ => (hproj z hz₀ hz₁).2.2)
      atlas g b hg hf
      hpos (fun t => by intro y hy; exact hchartConnection t y hy)
      β Fs (fun e => (hβ e).1) (fun e => (hspatial e).2.2.2.2.2.2.2)
      hb hfull hp hz
  exact discharge_for_actual_raw.{u} (K := K) (d := d) (ν := ν) (omega := x.val)
    ell bd hg raw.2.1 raw.2.2.1 hf rfl (fun e => ⟨hf e, hdiag e⟩)
    hN hjoint rfl rfl rfl charge.1 charge.2.1 charge.2.2.1 charge.2.2.2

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
  ∃ S : ASDSetup.Raw.{u} d ν x.val,
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.boundary = bd ∧
    S.BoundaryIsFlat ∧
    EndpointIndexContracts.AbelianBoundary S ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν x.val S.boundary ∧
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    S.order = 4 ∧ S.weight = (fun _ => 1) ∧ S.delta = (fun _ => 0) ∧
    ∀ order : ℕ, 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement S.completion → ℝ) (delta : Bool → ℝ),
    let R : ASDSetup.Raw.{u} d ν x.val := { S with order := order }
    let T := EndpointIndexContracts.withWeight R delta weight
    T.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention T ∧
    ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
    T.boundary = bd ∧
    T.BoundaryIsFlat ∧
    EndpointIndexContracts.AbelianBoundary T ∧
    ASDReference.BoundaryNormalForm ν ell T.boundary ∧
    ASDReference.JointReferenceExistenceGoal T.bundle ν x.val T.boundary ∧
    T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
    ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
      4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2 ∧
    (∀ μ' : ASDGeometry.VolumeMeasure T.completion,
      ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ' →
      μ' = T.measure ∧
      ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ' T.reference ∧
      ASDConfiguration.kappa T.bundle T.metricData.metric μ' T.reference =
        4 * (positiveDoublePointCount d : ℝ) * x.val ^ 2) ∧
    (∀ a b : R.Configuration, T.Equivalent a b ↔ R.Equivalent a b) ∧
    (∀ a : R.Configuration, T.Reducible a ↔ R.Reducible a) ∧
    ∀ Z : EndpointIndexContracts.TopologyData d,
      (∀ (a : R.Configuration) (k l : ℝ),
        Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation R a k l) ∧
      (∀ k l : ℝ, Z.bulk T k l = Z.bulk R k l) ∧
      ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
        (∀ a : R.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation R a.val k l)) ∧
      ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂) ↔
        (∀ (a : R.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
          Z.PhysicalNumbersRelation R a k₁ l₁ → Z.PhysicalNumbersRelation R a k₂ l₂ →
          k₁ = k₂ ∧ l₁ = l₂)) ∧
      (∀ (a : R.Configuration) (j : ℤ),
        (∀ i : ℤ, R.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
        ∀ r : ℝ, Z.DefectRelation R a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
      ∀ (a : R.Configuration) (r : ℝ),
        Z.DefectRelation T a r ↔
          ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
            Z.PhysicalNumbersRelation R a k l ∧ r = (i : ℝ) - Z.bulk R k l := oneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSpectralBoundarySuppliesChargedRawSetupsAtEveryOrder
