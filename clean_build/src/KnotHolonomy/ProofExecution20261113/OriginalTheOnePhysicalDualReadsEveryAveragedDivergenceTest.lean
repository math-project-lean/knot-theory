import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedPushforwardAlreadyTestsAllOrbitSums
import KnotHolonomy.ProofExecution20261113.OriginalAllOrdinaryScalarTestsUseTheSamePhysicalDualVectorOnTheCover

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalDualReadsEveryAveragedDivergenceTest

universe u

theorem the_one_physical_dual_reads_every_averaged_divergence_test :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let E := Model 4;
        ∀ α β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
          (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
            let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
            Integrable T S.measure ∧ (∫ q, T q ∂S.measure) = 0) →
        let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k;
        let V := fun x : E => if h : x ∈ D then
          (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0;
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ δ, ∀ x ∈ D, V (O δ x) = δ.val.1 (V x)) ∧
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            (∫ z in Ω, ρ z * fderiv ℝ F z (V z)) = 0 := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU e φ E α β hab htest u V
  have hdual :=
    OriginalAllOrdinaryScalarTestsUseTheSamePhysicalDualVectorOnTheCover.all_ordinary_scalar_tests_use_the_same_physical_dual_vector_on_the_cover
      S hG s hν α
  obtain ⟨Γ, hfin, hpres, hball, hstable, hsame, hsum⟩ :=
    OriginalTheNormalizedPushforwardAlreadyTestsAllOrbitSums.the_normalized_pushforward_already_tests_all_orbit_sums
      S hG s R hν hR hU α β hab htest V hdual.2.2.2
  let _ : Fintype Γ := hfin
  refine ⟨Γ, hfin, hpres, hball, hstable, ?_, hsum⟩
  intro δ
  exact hdual.2.1 δ.val.1 (hsame δ)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let E := Model 4;
        ∀ α β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
          (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
            let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
            Integrable T S.measure ∧ (∫ q, T q ∂S.measure) = 0) →
        let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k;
        let V := fun x : E => if h : x ∈ D then
          (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0;
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ δ, ∀ x ∈ D, V (O δ x) = δ.val.1 (V x)) ∧
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            (∫ z in Ω, ρ z * fderiv ℝ F z (V z)) = 0 := the_one_physical_dual_reads_every_averaged_divergence_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalDualReadsEveryAveragedDivergenceTest
