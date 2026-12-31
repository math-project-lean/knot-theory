import KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisScalarReadAlreadyAgreesWithTheSamePhysicalCovectorAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalEachMeasurableAxisRowAlreadyHasTheRequiredSquareIntegrability
import KnotHolonomy.ProofExecution20261113.OriginalOnlySevenPuncturedScalarMomentsRemainAtTheActualSurfacePoint

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheDivergenceOfTheChosenScalarLiftRemainsOnThePuncturedBall

universe u

theorem only_the_divergence_of_the_chosen_scalar_lift_remains_on_the_punctured_ball :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let chart := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    ∀ (hG : S.GeometryConditions) (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
    Integrable F S.measure →
    ∀ (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let X := fun (x : E) (i : Fin 4) => a x (b i);
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let Ω := Metric.ball c R;
      0 < R → Metric.closedBall c R ⊆ U →
      (∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ 0 < ρ c ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0) →
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball c r₁
      Metric.closedBall c r₁ ⊆ U ∧
      ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
        (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
          H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (b i))) := by
  intro Knot disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro chart α hα hLoc hν hG β heq F hF s R C D φ j E a b X gc g c U Ω hR hU hdensity
  obtain ⟨ρ, hρ, hpos, hdiv⟩ := hdensity
  obtain ⟨hm, hread, _, _, _, hcurl⟩ :=
    OriginalEveryOffAxisScalarReadAlreadyAgreesWithTheSamePhysicalCovectorAlmostEverywhere.every_off_axis_scalar_read_already_agrees_with_the_same_physical_covector_almost_everywhere
      S α hα hLoc hν hG β heq s R hR hU
  have hX : ∀ i, MemLp (fun z => X z i) 2 (volume.restrict Ω) :=
    OriginalEachMeasurableAxisRowAlreadyHasTheRequiredSquareIntegrability.each_measurable_axis_row_already_has_the_required_square_integrability
      S hG s R hν hR hU β hF X hm hread
  have htests (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (hs : tsupport f ⊆ Ω ∩ D) :
      (∀ i k : Fin 4, (∫ z in Ω, X z i * fderiv ℝ f z (b k)) =
        ∫ z in Ω, X z k * fderiv ℝ f z (b i)) ∧
      (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0 := by
    refine ⟨?_, hdiv f hf hc hs⟩
    intro i k
    have hr (l m : Fin 4) :
        (∫ z in Ω, X z l * fderiv ℝ f z (b m)) = ∫ z, X z l * fderiv ℝ f z (b m) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hz' : z ∉ tsupport f := fun h => hz (hs h).1
      simp [fderiv_of_notMem_tsupport ℝ hz']
    rw [hr i k, hr k i]
    exact hcurl f hf hc (fun _ h => (hs h).2) k i
  obtain ⟨r, hr, hrR, H, hsm, hHX⟩ :=
    OriginalOnlySevenPuncturedScalarMomentsRemainAtTheActualSurfacePoint.only_seven_punctured_scalar_moments_remain_at_the_actual_surface_point
      S hG s R ρ hρ hpos hν hR hU X hX htests
  refine ⟨r, hr, (Metric.closedBall_subset_closedBall hrR).trans hU, H, hsm, ?_⟩
  have hsub : Metric.ball c r ⊆ Ω := Metric.ball_subset_ball hrR
  have hsmall : ∀ᵐ z ∂volume.restrict (Metric.ball c r), ∀ h : z ∈ D, ∀ i,
      X z i = β (φ ⟨z,h⟩) (j ⟨z,h⟩ (b i)) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hread
  filter_upwards [hHX, hsmall] with z hz hβ
  intro h i
  exact (congrFun hz i).trans (hβ h i)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let chart := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    ∀ (hG : S.GeometryConditions) (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
    Integrable F S.measure →
    ∀ (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let X := fun (x : E) (i : Fin 4) => a x (b i);
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let Ω := Metric.ball c R;
      0 < R → Metric.closedBall c R ⊆ U →
      (∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ 0 < ρ c ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0) →
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball c r₁
      Metric.closedBall c r₁ ⊆ U ∧
      ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
        (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
          H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (b i))) := only_the_divergence_of_the_chosen_scalar_lift_remains_on_the_punctured_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheDivergenceOfTheChosenScalarLiftRemainsOnThePuncturedBall
