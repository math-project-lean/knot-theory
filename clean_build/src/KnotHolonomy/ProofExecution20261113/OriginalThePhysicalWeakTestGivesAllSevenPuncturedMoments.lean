import KnotHolonomy.ProofExecution20261113.OriginalAllTheScalarPairingsOfTheOneInverseDualAreContinuousOffAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalDualReadsEveryAveragedDivergenceTest
import KnotHolonomy.ProofExecution20261113.OriginalTheActualOrbitReadNeedsNoInvarianceOfItsDensity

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


namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalWeakTestGivesAllSevenPuncturedMoments

universe u

theorem the_physical_weak_test_gives_all_seven_punctured_moments :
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
    (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
      let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
      Integrable T S.measure ∧ (∫ q, T q ∂S.measure) = 0) →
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
      ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ 0 < ρ c ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0 := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro chart α hα hlocal hν hG β hβ F hF htest
    s R C D φ j E a b X gc g c U Ω hR hU
  let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q
  let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k
  let V := fun x : E => if h : x ∈ D then
    (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0
  have hpair :=
    OriginalAllTheScalarPairingsOfTheOneInverseDualAreContinuousOffAxis.all_the_scalar_pairings_of_the_one_inverse_dual_are_continuous_off_axis
      S α hα hlocal hν hG β hβ hF s R hR hU
  obtain ⟨Γ, hfin, hpres, hball, hstable, hequiv, hsum⟩ :=
    OriginalTheOnePhysicalDualReadsEveryAveragedDivergenceTest.the_one_physical_dual_reads_every_averaged_divergence_test
      S hG s R hν hR hU α β hβ htest
  let _ : Fintype Γ := hfin
  obtain ⟨Δ, hΔ, hpos, hweak⟩ :=
    OriginalTheActualOrbitReadNeedsNoInvarianceOfItsDensity.the_actual_orbit_read_needs_no_invariance_of_its_density
      S hG s R hν hR hU hpair.1 Γ hpres hball hstable V hequiv
      (fun f hf _ _ => (hpair.2 f hf).1) hsum
  obtain ⟨_, _, _, _, hae, _⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit
      S hG s R hν hR hU
  refine ⟨Δ, hΔ, hpos, ?_⟩
  intro f hf hc hs
  refine Eq.trans ?_ (hweak f hf hc hs)
  apply integral_congr_ae
  filter_upwards [hae] with z hz
  exact congrArg (fun t : ℝ => Δ z * t) ((hpair.2 f hf).2 z hz).symm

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
    (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
      let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
      Integrable T S.measure ∧ (∫ q, T q ∂S.measure) = 0) →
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
      ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ 0 < ρ c ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0 := the_physical_weak_test_gives_all_seven_punctured_moments.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalWeakTestGivesAllSevenPuncturedMoments
