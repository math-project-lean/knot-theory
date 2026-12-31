import KnotHolonomy.ProofExecution20261113.OriginalTheSameNormalizedWindowCoversEveryOffAxisOrbitInTheTestBall
import KnotHolonomy.ProofExecution20261113.OriginalACompleteFiniteOrbitOfOnePuncturedProbeGivesTheSamePhysicalTest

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNormalizedWindowReadsAllPhysicalOrbitTests

universe u

theorem one_normalized_window_reads_all_physical_orbit_tests :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          let φ : D → P := ASDAdjoint.coverPoint ν C;
          let j := ASDAdjoint.coverTangent ν C;
          let E := Model 4;
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∩ D ∧
            ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
              HasCompactSupport χ ∧
              tsupport χ ⊆ W ∧
              (∀ z : D, χ (φ z) = F z.val) ∧
              ∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU
  obtain ⟨hD,hρ,hpos,hW,hflat,q,hq,hpush,hpoint,hwindow,Γ,hfin,
      hmul,hpres,hball,hstable,horbit,hfib⟩ :=
    OriginalTheSameNormalizedWindowCoversEveryOffAxisOrbitInTheTestBall.the_same_normalized_window_covers_every_off_axis_orbit_in_the_test_ball
      S hG s R hν hR hU
  let _ : Fintype Γ := hfin
  refine ⟨hD,hρ,hpos,hW,hflat,q,hq,hpush,hpoint,Γ,hfin,hmul,hpres,hball,hstable,horbit,?_⟩
  intro φ j E f hf hc hs F
  obtain ⟨hF,hFc,hFs,χ,hχ,hχc,hχs,hvalue,hderiv⟩ :=
    OriginalACompleteFiniteOrbitOfOnePuncturedProbeGivesTheSamePhysicalTest.a_complete_finite_orbit_of_one_punctured_probe_gives_the_same_physical_test
      S hν s Ω Γ hmul hball hstable hfib f hf hc hs
  refine ⟨hF,hFc,hFs,χ,hχ,hχc,?_,hvalue,hderiv⟩
  intro x hx
  obtain ⟨z,hz,hxval⟩ := hχs hx
  rw [← hxval]
  exact hwindow z (hFs hz).1

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          let φ : D → P := ASDAdjoint.coverPoint ν C;
          let j := ASDAdjoint.coverTangent ν C;
          let E := Model 4;
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∩ D ∧
            ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
              HasCompactSupport χ ∧
              tsupport χ ⊆ W ∧
              (∀ z : D, χ (φ z) = F z.val) ∧
              ∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := one_normalized_window_reads_all_physical_orbit_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneNormalizedWindowReadsAllPhysicalOrbitTests
