import KnotHolonomy.ProofExecution20261113.AdjointTensorRealization
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open AdjointTensorRealization CFCMetricReadout
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover

universe u

open private global_adjoint_smooth_section_with_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

/- At an off-axis point a prescribed value is tested by a single global
   section. In particular its derivative is the same in the two equations,
   without any requirement on its first jet. -/
private theorem coefficient_on_the_same_lift
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (C : ASDAdjoint.OrbifoldChart S.bundle ν omega)
    (B B' : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
    (hB : ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
      S.reference.val.val S.nativeAdjoint B)
    (hB' : ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
      S.reference.val.val S.nativeAdjoint B')
    (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart) :
    B z.val = B' z.val := by
  let G := S.completion
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro a
  let q := ASDAdjoint.coverPoint ν C.chart z
  let frame := C.fiberIsometry z
  obtain ⟨σ,hσ,hval⟩ :=
    global_adjoint_smooth_section_with_value S q (frame.symm a)
  have hframe : frame (σ q) = a := by
    rw [hval, LinearIsometryEquiv.apply_symm_apply]
  have hlift : ASDAdjoint.localLift S.bundle C σ z.val = a := by
    have h : ASDAdjoint.localLift S.bundle C σ z.val = frame (σ q) :=
      dite_eq_left z.property
    exact h.trans hframe
  have first := hB.2.2 σ hσ z v
  have second := hB'.2.2 σ hσ z v
  have heq :
      B z.val v (ASDAdjoint.localLift S.bundle C σ z.val) =
      B' z.val v (ASDAdjoint.localLift S.bundle C σ z.val) :=
    add_left_cancel (first.trans second.symm)
  rw [hlift] at heq
  exact heq

/- The second reconstruction is only assumed to recover the indicated
   coefficient. Its values on other endomorphisms play no role. -/
private theorem same_recovered_coefficient
    (L L' : (V →L[ℝ] V) →L[ℝ] V)
    (hL : Function.LeftInverse L bracket)
    (A A' : Model 4 →L[ℝ] V →L[ℝ] V)
    (hA : A = A')
    (v : Model 4)
    (hrec : bracket (L' (A' v)) = A' v) :
    L (A v) = L' (A' v) := by
  calc
    L (A v) = L (A' v) := congrArg (fun T : Model 4 →L[ℝ] V →L[ℝ] V => L (T v)) hA
    _ = L (bracket (L' (A' v))) := congrArg L hrec.symm
    _ = L' (A' v) := hL (L' (A' v))

/- The unit weight in PhysicalRealization leaves precisely the metric
   coefficients. Injectivity is used at the original physical fiber. -/
private theorem same_unit_weight_tensor :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
        (a a' : ASDAdjoint.CovariantTensor E 1),
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          g ASDDomains.coefficientBasis (fun _ => 1) a q =
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          g ASDDomains.coefficientBasis (fun _ => 1) a' q →
        a q = a' q := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q a a' h
  have hinj := (originalTensorReadout_bijective E J g q 1).1
  apply hinj
  simpa only [CovariantWeakSobolev.weightedTensor,
    originalTensorReadout_full_value, one_mul] using h

private theorem physical_representatives_agree :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let E := S.bundle
      let J := S.adjoint
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      ∀ (x : S.Configuration) (a a' : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a →
        ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a' →
        ∀ᵐ q ∂S.measure, a q = a' q := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro x a a' ha ha'
  unfold ASDDomains.PhysicalRealization at ha ha'
  have hread :
      (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a q) =ᵐ[S.measure]
      (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a' q) :=
    Filter.EventuallyEq.trans ha (Filter.EventuallyEq.symm ha')
  filter_upwards [hread] with q hq
  exact same_unit_weight_tensor E J S.metricData.metric q a a' hq

/- Pull an event back along the measurable extension of the coverPoint
   map, retaining its off-axis witness. This applies to predicates on
   dependent fibers without choosing any global trivialization. -/
private theorem physical_event_on_the_cover :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI : MeasurableSpace P := borel P
      ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let Ω := Metric.ball c R
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource G ν C →
        ∀ (H : P → Prop), (∀ᵐ y ∂S.measure, H y) →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω,
            ∃ hz : z ∈ D, H (ASDAdjoint.coverPoint ν C ⟨z,hz⟩) := by
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hG s c R C D Ω hc hR hClosed H hH
  let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let flat := (volume : Measure (Model 4)).restrict Ω
  let μρ := flat.withDensity (fun z => ENNReal.ofReal (ρ z))
  let W : Set P :=
    {y | y.val ∈ C.chart.target ∧ dist (C.chart.symm y.val) c < R}
  obtain ⟨_,hρ,hpos,_,q,hq,hmap,hcover⟩ :=
    the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
      S hG s c R hc hR hClosed
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) flat :=
    hρ.continuous.measurable.ennreal_ofReal.aemeasurable
  have hnz : ∀ᵐ z ∂flat, ENNReal.ofReal (ρ z) ≠ 0 :=
    Filter.Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hpos z)).ne'
  have hac : flat ≪ μρ :=
    withDensity_absolutelyContinuous' hmeas hnz
  have hres : ((S.measure : Measure P).restrict W) ≪ (S.measure : Measure P) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hmapped := hres.ae_le hH
  rw [← hmap] at hmapped
  have hpull : ∀ᵐ z ∂μρ, H (q z) :=
    ae_of_ae_map hq.aemeasurable hmapped
  have hactual : ∀ᵐ z ∂μρ,
      ∃ hz : z ∈ D, H (ASDAdjoint.coverPoint ν C ⟨z,hz⟩) := by
    filter_upwards [hcover,hpull] with z hz hqz
    obtain ⟨hoff,_,heq⟩ := hz
    refine ⟨hoff, ?_⟩
    rw [← heq]
    exact hqz
  exact hac.ae_le hactual

theorem the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
      let C := S.atlas.charts s
      let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let Ω := Metric.ball c R
      let p := ASDAdjoint.coverPoint ν C.chart
      ASDGeometry.normalProjection c = 0 → 0 < R →
      Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      (∀ (B B' : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
          (L L' : (V →L[ℝ] V) →L[ℝ] V),
        ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint B →
        ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint B' →
        Function.LeftInverse L bracket →
        (∀ i z, z ∈ Ω → bracket (L' (B' z (e i))) = B' z (e i)) →
        ∀ z : ↥D, B z.val = B' z.val ∧
          (z.val ∈ Ω → ∀ i, L (B z.val (e i)) = L' (B' z.val (e i)))) ∧
      ∀ (x : S.Configuration) (a a' : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a →
        ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a' →
        (∀ᵐ q ∂S.measure, a q = a' q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω, ∃ hz : z ∈ D,
          a (p ⟨z,hz⟩) = a' (p ⟨z,hz⟩) := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro e hG s c R C D Ω p hc hR hClosed
  constructor
  · intro B B' L L' hB hB' hL hrec z
    have hcoeff : B z.val = B' z.val :=
      coefficient_on_the_same_lift S C B B' hB hB' z
    refine ⟨hcoeff, ?_⟩
    intro hz i
    exact same_recovered_coefficient L L' hL
      (B z.val) (B' z.val) hcoeff (e i) (hrec i z.val hz)
  · intro x a a' ha ha'
    have hphysical : ∀ᵐ q ∂S.measure, a q = a' q :=
      physical_representatives_agree S x a a' ha ha'
    refine ⟨hphysical, ?_⟩
    exact physical_event_on_the_cover S hG s c R hc hR hClosed
      (fun q => a q = a' q) hphysical

end KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
