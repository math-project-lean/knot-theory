import KnotHolonomy.ProofExecution20261113.OriginalOneNormalizedWindowReadsAllPhysicalOrbitTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedPushforwardAlreadyTestsAllOrbitSums

universe u

private theorem derivative_vanishes_off_window
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (χ : P → ℝ) (W : Set P) (hs : tsupport χ ⊆ W)
    (p : P) (hp : p ∉ W) :
    mvfderiv (𝓡 4) χ p = 0 := by
  have hout : p ∈ (closure (Function.support χ))ᶜ :=
    fun h => hp (hs h)
  have hzero : χ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with x hx
    by_contra hn
    exact hx (subset_closure hn)
  rw [KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq
    (𝓡 4) hzero, mvfderiv_const]

private theorem transfer_window_integral
    {P : Type u} [MeasurableSpace P]
    (μ : Measure P) (W : Set P) (Ω D : Set (Model 4))
    (ρ : Model 4 → ℝ) (hρ : Continuous ρ) (hpos : ∀ z, 0 < ρ z)
    (hflat : ∀ᵐ z ∂volume.restrict Ω, z ∈ D)
    (q : Model 4 → P) (hq : Measurable q)
    (hpush : Measure.map q ((volume.restrict Ω).withDensity
      (fun z => ENNReal.ofReal (ρ z))) = μ.restrict W)
    (T : P → ℝ) (hi : Integrable T μ) (hz : (∫ p, T p ∂μ) = 0)
    (hout : ∀ p, p ∉ W → T p = 0)
    (Y : Model 4 → ℝ) (hread : ∀ z ∈ D, T (q z) = Y z) :
    (∫ z in Ω, ρ z * Y z) = 0 := by
  let d := fun z => ENNReal.ofReal (ρ z)
  let η := (volume.restrict Ω).withDensity d
  let H := fun z => T (q z)
  have hd : AEMeasurable d (volume.restrict Ω) :=
    hρ.measurable.aemeasurable.ennreal_ofReal
  have hfinite : ∀ᵐ z ∂volume.restrict Ω, d z < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hmap : Measure.map q η = μ.restrict W := hpush
  have hm : AEStronglyMeasurable T (Measure.map q η) := by
    rw [hmap]
    exact hi.restrict.aestronglyMeasurable
  calc
    (∫ z in Ω, ρ z * Y z) = ∫ z in Ω, (d z).toReal • H z := by
      apply integral_congr_ae
      filter_upwards [hflat] with z hzD
      change ρ z * Y z = (ENNReal.ofReal (ρ z)).toReal • T (q z)
      rw [ENNReal.toReal_ofReal (hpos z).le, smul_eq_mul, hread z hzD]
    _ = ∫ z, H z ∂η :=
      (integral_withDensity_eq_integral_toReal_smul₀ hd hfinite H).symm
    _ = ∫ p, T p ∂(Measure.map q η) :=
      (integral_map hq.aemeasurable hm).symm
    _ = ∫ p in W, T p ∂μ := by rw [hmap]
    _ = ∫ p, T p ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hout
    _ = 0 := hz

theorem the_normalized_pushforward_already_tests_all_orbit_sums :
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
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
        ∀ α β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
          (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
            let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
            Integrable T S.measure ∧ (∫ q, T q ∂S.measure) = 0) →
          ∀ V : E → E,
          (∀ (χ : P → ℝ) (F : E → ℝ),
            (∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v) →
            ∀ z : D, (∑ k : Fin 4,
              mvfderiv (𝓡 4) χ (φ z) (e (φ z) k) * α (φ z) (e (φ z) k)) =
                fderiv ℝ F z.val (V z.val)) →
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ δ, ∀ z : D, ∃ w : D, w.val = O δ z.val ∧ φ w = φ z) ∧
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            (∫ z in Ω, ρ z * fderiv ℝ F z (V z)) = 0 := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU e φ j E α β hab htest V hdual
  obtain ⟨_, hρ, hpos, _, hflat, q, hq, hpush, hpoint, Γ, hfin,
      _, hpres, hball, hstable, horbit, htests⟩ :=
    OriginalOneNormalizedWindowReadsAllPhysicalOrbitTests.one_normalized_window_reads_all_physical_orbit_tests
      S hG s R hν hR hU
  let _ : Fintype Γ := hfin
  let O := fun γ : Γ => γ.val.1.toHomeomorph
  refine ⟨Γ, hfin, hpres, hball, hstable, ?_, ?_⟩
  · intro δ z
    have hw : O δ z.val ∈ D := hstable δ z.property
    refine ⟨⟨O δ z.val, hw⟩, rfl, ?_⟩
    calc
      φ ⟨O δ z.val, hw⟩ = q (O δ z.val) := (hpoint _ hw).symm
      _ = q z.val := ((horbit z.val z.property _ hw).2 ⟨δ, rfl⟩).symm
      _ = φ z := hpoint z.val z.property
  · intro f hf hc hs F
    obtain ⟨_, _, _, χ, hχ, hχc, hχs, _, hdiff⟩ := htests f hf hc hs
    let T := fun p : P => ∑ k : Fin 4, mvfderiv (𝓡 4) χ p (e p k) * α p (e p k)
    let B := fun p : P => ∑ k : Fin 4, mvfderiv (𝓡 4) χ p (e p k) * β p (e p k)
    have heq : T =ᵐ[S.measure] B := by
      filter_upwards [hab] with p hp
      dsimp only [T, B]
      apply Finset.sum_congr rfl
      intro k _
      rw [hp (e p k)]
    have hB : Integrable B S.measure ∧ (∫ p, B p ∂S.measure) = 0 :=
      htest χ hχ hχc
    have hi : Integrable T S.measure := hB.1.congr heq.symm
    have hz : (∫ p, T p ∂S.measure) = 0 :=
      (integral_congr_ae heq).trans hB.2
    refine transfer_window_integral S.measure W Ω D ρ hρ.continuous hpos hflat
      q hq hpush T hi hz ?_ (fun z => fderiv ℝ F z (V z)) ?_
    · intro p hp
      have hoff := derivative_vanishes_off_window χ W hχs p hp
      simp [T, hoff]
    · intro z hzD
      rw [hpoint z hzD]
      exact hdual χ F hdiff ⟨z, hzD⟩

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
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
        ∀ α β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
          (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
            let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
            Integrable T S.measure ∧ (∫ q, T q ∂S.measure) = 0) →
          ∀ V : E → E,
          (∀ (χ : P → ℝ) (F : E → ℝ),
            (∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v) →
            ∀ z : D, (∑ k : Fin 4,
              mvfderiv (𝓡 4) χ (φ z) (e (φ z) k) * α (φ z) (e (φ z) k)) =
                fderiv ℝ F z.val (V z.val)) →
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
          letI : Fintype Γ := hfin;
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ δ, ∀ z : D, ∃ w : D, w.val = O δ z.val ∧ φ w = φ z) ∧
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            (∫ z in Ω, ρ z * fderiv ℝ F z (V z)) = 0 := the_normalized_pushforward_already_tests_all_orbit_sums.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedPushforwardAlreadyTestsAllOrbitSums
