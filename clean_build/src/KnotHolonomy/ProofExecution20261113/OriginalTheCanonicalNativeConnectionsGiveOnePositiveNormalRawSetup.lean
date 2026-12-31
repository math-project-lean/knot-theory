import KnotHolonomy.ProofExecution20261113.EndGeometryConstruction
import KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function Bundle Manifold MeasureTheory
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup

universe u

/-- Read both product rules on the very same sections and tangent vectors.
No identification of the two endomorphism bundles is required. -/
private theorem nativeProductRules :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (J : ASDAdjoint.Geometry E) (H : ASDWeightedGauge.EndGeometry E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (DE : ASDWeightedGauge.NativeEndConnection E H Aref.val.val),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    CovariantDerivative.ContMDiffCovariantDerivative DE.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    ∀ (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E),
      ASDWeightedGauge.SmoothEndSection E H T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) +
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) := by
  intro K d G E Aref J H Dref DE
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  refine ⟨Dref.property.1, DE.property.1, ?_, ?_⟩
  · intro T σ hT hσ q v
    have h := Dref.property.2 T σ hT hσ q v
    refine ⟨h, ?_⟩
    unfold ASDAdjoint.derivativeAction at h
    exact (eq_sub_iff_add_eq.mp h).symm
  · intro T σ hT hσ q v
    have h := DE.property.2 T σ hT hσ q v
    exact ⟨h, (eq_sub_iff_add_eq.mp h).symm⟩

/-- Recover both original targets using the fields of the input record.
In particular the chartwise coefficients come from that record's atlas. -/
private theorem referenceGoalsFromRaw :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omegaReal : ℝ}
    (S : ASDSetup.Raw.{u} d ν omegaReal),
    S.GeometryConditions →
    ASDReference.ReferenceExistenceGoal S.bundle S.metricData omegaReal S.boundary ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν omegaReal S.boundary := by
  intro K d ν omegaReal S h
  constructor
  · exact ⟨S.normalReduction, S.cutoff, S.angularForm, S.ambientReference, S.reference,
      h.ambient_smooth, h.ambient_su2, h.parallelReduction, h.angular,
      h.normalReference, h.ends⟩
  · exact ⟨S.metricData, S.measure, S.normalReduction, S.cutoff, S.angularForm,
      S.ambientReference, S.reference, S.adjoint, S.nativeAdjoint, S.atlas,
      h.metric, h.volume, h.ambient_smooth, h.ambient_su2, h.parallelReduction,
      h.angular, h.normalReference, h.ends, h.atlasReduction, h.coverConnection⟩

/-- Moving the singular term to the left exhibits its sign and makes
agreement in a direction annihilated by the angular form explicit. -/
private theorem normalReadout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (omegaReal : ℝ)
    (D : ASDGeometry.MetricData G)
    (red : ASDReference.NormalReduction E)
    (Abar : ASDReference.AmbientConnection E)
    (Aref : ASDConfiguration.SmoothSU2Connection E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (χ : ℝ → ℝ)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omegaReal η Abar Aref →
    (∀ (σ : ∀ y : Completion.Ambient d, E.AmbientFiber y),
      ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      let a := (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q v)
      let b := Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)
      (∀ hq : q.val ∈ red.neighborhood,
        a + (omegaReal * η q v) • ASDReference.residueAction E red ⟨q.val, hq⟩ (σ q.val) = b) ∧
      (q.val ∉ red.neighborhood → η q = 0 ∧ a = b) ∧
      (η q v = 0 → a = b)) := by
  intro K d G E omegaReal D red Abar Aref χ η hang hnormal σ hσ q v a b
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  classical
  have h := hnormal σ hσ q v
  have inside : ∀ hq : q.val ∈ red.neighborhood,
      a + (omegaReal * η q v) • ASDReference.residueAction E red ⟨q.val, hq⟩ (σ q.val) = b := by
    intro hq
    rw [dite_eq_left hq] at h
    exact eq_sub_iff_add_eq.mp h
  have outside : q.val ∉ red.neighborhood → η q = 0 ∧ a = b := by
    intro hq
    rw [dite_eq_right hq, sub_zero] at h
    exact ⟨hang.2.2.2.2.1 q hq, h⟩
  refine ⟨inside, outside, ?_⟩
  intro hv
  by_cases hq : q.val ∈ red.neighborhood
  · have hsum := inside hq
    rw [hv, mul_zero, zero_smul, add_zero] at hsum
    exact hsum
  · exact (outside hq).2

/-- The volume comparison applies also when a later consumer varies
the connection on the fixed bundle. It needs no integrability premise. -/
private theorem volumeOnTheSameRawBundle :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omegaReal : ℝ}
    (S : ASDSetup.Raw.{u} d ν omegaReal),
    S.GeometryConditions →
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' A ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A) ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric μ' A =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A) := by
  intro K d ν omegaReal S h μ' hμ'
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  have heq : μ' = S.measure :=
    ASDMetricVolumeConstruction.metricVolume_unique (G := S.completion)
      S.metricData.metric μ' S.measure hμ' h.volume
  refine ⟨heq, fun A => ?_⟩
  subst μ'
  exact ⟨Iff.rfl, rfl⟩

/-- The order, weight and end rates are free after the two native
connections are fixed. All projection equalities refer to one record. -/
theorem theCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (ν : ℕ) (omegaReal : ℝ)
    (D : ASDGeometry.MetricData G)
    (red : ASDReference.NormalReduction E)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omegaReal)
    (Abar : ASDReference.AmbientConnection E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (bd : ASDReference.BoundaryConnections (K := K)),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    ∀ (χ : ℝ → ℝ)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ASDGeometry.MetricConditions G ν D →
    ASDGeometry.MetricVolumeCondition G D.metric μ →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omegaReal η Abar Aref →
    ASDReference.EndReferenceCondition E bd Aref →
    ASDReference.AtlasReductionCondition E D red atlas →
    (∀ t : Completion.Surface d,
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E (atlas.charts t) J Aref.val.val Dref C) →
    (∀ t, ASDNormalConventions.PositiveNormalChartCondition G (D.normalCharts t)) →
    ASDNormalConventions.NormalConnectionCompatibility G D →
    ASDCharacteristicNumbers.ReductionEndCondition E red →
    (∀ S : ASDSetup.Raw.{u} d ν omegaReal, S.boundary = bd → S.BoundaryIsFlat) →
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    ∀ (order : ℕ), 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement G → ℝ) (delta : Bool → ℝ),
    let S : ASDSetup.Raw.{u} d ν omegaReal :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, red, χ, η, Abar, bd⟩
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.BoundaryIsFlat ∧
    S.completion = G ∧
    S.bundle = E ∧
    S.adjoint = J ∧
    S.endGeometry = H ∧
    S.atlas = atlas ∧
    S.metricData = D ∧
    S.measure = μ ∧
    S.reference = Aref ∧
    S.nativeAdjoint = Dref ∧
    S.nativeEnd = DE ∧
    S.order = order ∧
    S.weight = weight ∧
    S.delta = delta ∧
    S.normalReduction = red ∧
    S.cutoff = χ ∧
    S.angularForm = η ∧
    S.ambientReference = Abar ∧
    S.boundary = bd ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' A ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A) ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric μ' A =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A) ∧
    ASDReference.ReferenceExistenceGoal S.bundle S.metricData omegaReal S.boundary ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν omegaReal S.boundary ∧
    (∀ (σ : ∀ y : Completion.Ambient d, E.AmbientFiber y),
      ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      let a := (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q v)
      let b := Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)
      (∀ hq : q.val ∈ red.neighborhood,
        a + (omegaReal * η q v) • ASDReference.residueAction E red ⟨q.val, hq⟩ (σ q.val) = b) ∧
      (q.val ∉ red.neighborhood → η q = 0 ∧ a = b) ∧
      (η q v = 0 → a = b)) ∧
    H = Classical.choice (EndGeometryConstruction.endGeometryGoal E) ∧
    DE = Classical.choice (NativeEndConnectionConstruction.nativeEndConnectionGoal E H Aref) ∧
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    CovariantDerivative.ContMDiffCovariantDerivative DE.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    ∀ (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E),
      ASDWeightedGauge.SmoothEndSection E H T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) +
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) := by
  intro K d G E ν omegaReal D red atlas Abar Aref bd
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro μ J Dref χ η hmetric hvol hsm hsu hpar hang hnormal hends hred hcover
    hpos hconn hend hflat H DE order horder weight delta S
  have hgeom : S.GeometryConditions := {
    order_admissible := horder
    metric := hmetric
    volume := hvol
    ambient_smooth := hsm
    ambient_su2 := hsu
    parallelReduction := hpar
    angular := hang
    normalReference := hnormal
    ends := hends
    atlasReduction := hred
    coverConnection := hcover
  }
  have hpositive : ASDNormalConventions.PositiveNormalConvention S := ⟨hpos, hconn⟩
  have hboundary : S.BoundaryIsFlat := hflat S rfl
  obtain ⟨href, hjoint⟩ := referenceGoalsFromRaw S hgeom
  exact ⟨hgeom, hpositive, hend, hboundary,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    volumeOnTheSameRawBundle S hgeom,
    href, hjoint, normalReadout E omegaReal D red Abar Aref χ η hang hnormal,
    EndGeometryConstruction.endGeometry_full_value E,
    NativeEndConnectionConstruction.nativeEndConnection_full_value E H Aref,
    nativeProductRules E Aref J H Dref DE⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (ν : ℕ) (omegaReal : ℝ)
    (D : ASDGeometry.MetricData G)
    (red : ASDReference.NormalReduction E)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omegaReal)
    (Abar : ASDReference.AmbientConnection E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (bd : ASDReference.BoundaryConnections (K := K)),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    ∀ (χ : ℝ → ℝ)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ASDGeometry.MetricConditions G ν D →
    ASDGeometry.MetricVolumeCondition G D.metric μ →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omegaReal η Abar Aref →
    ASDReference.EndReferenceCondition E bd Aref →
    ASDReference.AtlasReductionCondition E D red atlas →
    (∀ t : Completion.Surface d,
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E (atlas.charts t) J Aref.val.val Dref C) →
    (∀ t, ASDNormalConventions.PositiveNormalChartCondition G (D.normalCharts t)) →
    ASDNormalConventions.NormalConnectionCompatibility G D →
    ASDCharacteristicNumbers.ReductionEndCondition E red →
    (∀ S : ASDSetup.Raw.{u} d ν omegaReal, S.boundary = bd → S.BoundaryIsFlat) →
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    ∀ (order : ℕ), 4 ≤ order →
    ∀ (weight : ASDGeometry.Complement G → ℝ) (delta : Bool → ℝ),
    let S : ASDSetup.Raw.{u} d ν omegaReal :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, red, χ, η, Abar, bd⟩
    S.GeometryConditions ∧
    ASDNormalConventions.PositiveNormalConvention S ∧
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction ∧
    S.BoundaryIsFlat ∧
    S.completion = G ∧
    S.bundle = E ∧
    S.adjoint = J ∧
    S.endGeometry = H ∧
    S.atlas = atlas ∧
    S.metricData = D ∧
    S.measure = μ ∧
    S.reference = Aref ∧
    S.nativeAdjoint = Dref ∧
    S.nativeEnd = DE ∧
    S.order = order ∧
    S.weight = weight ∧
    S.delta = delta ∧
    S.normalReduction = red ∧
    S.cutoff = χ ∧
    S.angularForm = η ∧
    S.ambientReference = Abar ∧
    S.boundary = bd ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' A ↔
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A) ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric μ' A =
          ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A) ∧
    ASDReference.ReferenceExistenceGoal S.bundle S.metricData omegaReal S.boundary ∧
    ASDReference.JointReferenceExistenceGoal S.bundle ν omegaReal S.boundary ∧
    (∀ (σ : ∀ y : Completion.Ambient d, E.AmbientFiber y),
      ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      let a := (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q v)
      let b := Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)
      (∀ hq : q.val ∈ red.neighborhood,
        a + (omegaReal * η q v) • ASDReference.residueAction E red ⟨q.val, hq⟩ (σ q.val) = b) ∧
      (q.val ∉ red.neighborhood → η q = 0 ∧ a = b) ∧
      (η q v = 0 → a = b)) ∧
    H = Classical.choice (EndGeometryConstruction.endGeometryGoal E) ∧
    DE = Classical.choice (NativeEndConnectionConstruction.nativeEndConnectionGoal E H Aref) ∧
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    CovariantDerivative.ContMDiffCovariantDerivative DE.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E Aref.val.val T σ q v ∧
        Aref.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (Aref.val.val σ q v)) ∧
    ∀ (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E),
      ASDWeightedGauge.SmoothEndSection E H T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) =
          Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) ∧
        Aref.val.val (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.FrobeniusEnd.toEnd _ (DE.val T q v) (σ q) +
            ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref.val.val σ q v) := theCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCanonicalNativeConnectionsGiveOnePositiveNormalRawSetup
