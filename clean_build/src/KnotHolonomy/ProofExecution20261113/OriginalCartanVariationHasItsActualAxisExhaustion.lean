import KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity
import KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open KnotHolonomy.Dots.Development.SingularAnalysis
open CovariantSobolev
open private curvature_unique original_reference_has_its_curvature from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_smul_fun from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private correctedSmoothSU2 from KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
open private actual_reference_curvature_is_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private coefficient_readout zero_jet_is_coefficient from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private cutoffStep from KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity
open private projectedRead_contracts original_weak_selfdual_readout metricOrientationSign_norm from KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private gradDensity gradDensity_measurable actual_compact_axis_capacity from KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
namespace KnotHolonomy.ProofExecution20261113.OriginalCartanVariationHasItsActualAxisExhaustion
universe u

/-- Nonnegative Fatou. No energy hypothesis on the limiting integrand. -/
private theorem takeLimit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hm : Measurable f) (hn : ∀ q, 0 ≤ f q)
    (F : ℕ → α → ℝ) (hF : ∀ i q, 0 ≤ F i q)
    (he : ∀ q, ∀ᶠ i in atTop, F i q = f q)
    (b : ℕ → ℝ) (c : ℝ) (hc : Tendsto b atTop (𝓝 c))
    (hi : ∀ i, Integrable (F i) μ ∧ (∫ q, F i q ∂μ) ≤ b i) :
    Integrable f μ ∧ (∫ q, f q ∂μ) ≤ c := by
  have hc0 : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall fun i =>
    (integral_nonneg (hF i)).trans (hi i).2)
  have H : (∫⁻ q, ENNReal.ofReal (f q) ∂μ) ≤ ENNReal.ofReal c := by
    have hl := lintegral_liminf_le' (μ := μ) (u := atTop) (f := fun i q =>
      ENNReal.ofReal (F i q)) (fun i => (hi i).1.aemeasurable.ennreal_ofReal)
    refine le_trans (le_of_eq ?_) (hl.trans ?_)
    · apply lintegral_congr
      intro q
      have ht : Tendsto (fun i => ENNReal.ofReal (F i q)) atTop (𝓝 (ENNReal.ofReal (f q))) :=
        tendsto_const_nhds.congr' ((he q).mono fun _ h => congrArg _ h.symm)
      exact ht.liminf_eq.symm
    · refine le_trans ?_ (le_of_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc).liminf_eq)
      refine Filter.liminf_le_liminf ?_
      refine Eventually.of_forall fun i => ?_
      change (∫⁻ q, ENNReal.ofReal (F i q) ∂μ) ≤ ENNReal.ofReal (b i)
      rw [← ofReal_integral_eq_lintegral_ofReal (hi i).1 (ae_of_all μ (hF i))]
      exact ENNReal.ofReal_le_ofReal (hi i).2
  have hf : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ hn)).mpr (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all μ hn)] at H
  exact ⟨hf,(ENNReal.ofReal_le_ofReal_iff hc0).mp H⟩

private theorem transfer {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f p e j r : α → ℝ) (hm : Measurable f) (hn : ∀ q, 0 ≤ f q)
    (hp : Integrable p μ) (he : Integrable e μ)
    (hi : (∫ q, p q ∂μ) = 2 * ∫ q, e q ∂μ)
    (hj : Integrable j μ) (hr : Integrable r μ)
    (h1 : ∀ q, f q ≤ 2 * p q + 2 * r q)
    (h2 : ∀ᵐ q ∂μ, e q ≤ 2 * j q + 2 * r q) :
    Integrable f μ ∧ (∫ q, f q ∂μ) ≤ 8 * (∫ q, j q ∂μ) + 10 * (∫ q, r q ∂μ) := by
  have hA : Integrable f μ :=
    ((hp.const_mul 2).add (hr.const_mul 2)).mono' hm.aestronglyMeasurable
      (ae_of_all μ fun q => by rw [Real.norm_eq_abs,abs_of_nonneg (hn q)]; exact h1 q)
  refine ⟨hA,?_⟩
  have ha := integral_mono hA ((hp.const_mul 2).add (hr.const_mul 2)) h1
  have hb := integral_mono_ae he ((hj.const_mul 2).add (hr.const_mul 2)) h2
  simp only [Pi.add_apply] at ha hb
  rw [integral_add (hp.const_mul 2) (hr.const_mul 2),integral_const_mul,integral_const_mul] at ha
  rw [integral_add (hj.const_mul 2) (hr.const_mul 2),integral_const_mul,integral_const_mul] at hb
  linarith only [hi,ha,hb]

private theorem sq_add {V : Type*} [SeminormedAddCommGroup V] (x y : V) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith only [h,sq_nonneg (‖x‖ - ‖y‖)]

private theorem sq_sub {V : Type*} [SeminormedAddCommGroup V] (x y : V) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg,norm_neg] using sq_add x (-y)

private theorem norm_real_sub (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith only [sq_nonneg (x-y)]

private theorem errorDerivative (θ p d e D H C G : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hh : 0 ≤ H)
    (ht : θ ^ 2 * H ≤ C) (hd : |d| ≤ D) (hg : e ^ 2 ≤ G) :
    (θ * e + p * d) ^ 2 * H ≤ 2 * (D ^ 2 * H + C * G) := by
  have h1 := mul_le_mul_of_nonneg_right (norm_real_sub (θ * e) (p * d)) hh
  have h2 := mul_le_mul ht hg (sq_nonneg e) ((mul_nonneg (sq_nonneg θ) hh).trans ht)
  have hp' := mul_le_mul_of_nonneg_right hp.2 (abs_nonneg d)
  have h3 : |p * d| ≤ D := by rw [abs_mul,abs_of_nonneg hp.1]; exact hp'.trans ((one_mul _).le.trans hd)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4
  have h5 := mul_le_mul_of_nonneg_right h4 hh
  linarith only [h1,h2,h5]

/-- The estimate is first exhausted across the deleted axis at fixed time
cut. Only then is the ambient compact allowed to escape on the two ends. -/
private theorem exhaust :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ∀ (f H : P → ℝ), Measurable f → (∀ q, 0 ≤ f q) →
    Integrable H μ → (∀ q, 0 ≤ H q) →
    (∀ a : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ originalCompletionCompactBody disk a → H q ≤ C) →
    ∀ Z : ℝ, (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      ∀ r : P → ℝ, Integrable r μ →
      (∀ q (i : Fin 4), (mvfderiv (𝓡 4) χ q (metricFrame g q i))^2 * H q ≤ r q) →
      Integrable (fun q => χ q ^ 2 * f q) μ ∧
        (∫ q, χ q ^ 2 * f q ∂μ) ≤ Z + 640 * (∫ q, r q ∂μ)) →
    Integrable f μ ∧ (∫ q, f q ∂μ) ≤ Z := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad b Adj Read Tan TanMap fixedTan
    hTan f H hfm hf hi hH hbound Z htest
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  obtain ⟨region, readTime, _anchor, _hregionEq, hdisj, hopen, hregion, _htimeEq,
      _htimeMeas, htime, _⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  obtain ⟨Λ, _hAnchor, _hΛ, hcutoffs⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hGeom region readTime hopen hdisj hregion htime
  dsimp only at hcutoffs
  obtain ⟨_, hcut, hgerm, ⟨B,hB,hderB⟩, hdata, _⟩ := hcutoffs
  let θA := fun (n : ℕ) (x : Completion.Ambient disk) =>
    1 - Λ false (3+(n : ℝ)) x - Λ true (3+(n : ℝ)) x
  let θ := fun (n : ℕ) (q : P) => θA n q.val
  let D := fun n q => ∑ i : Fin 4, |mvfderiv (𝓡 4) (θ n) q (metricFrame g q i)|
  have hθm (n : ℕ) : Measurable (θ n) := (hcut n).1.continuous.measurable
  have hb (n : ℕ) (q : P) : 0 ≤ θ n q ∧ θ n q ≤ 1 := (hcut n).2.1 q
  have hD (n : ℕ) : Measurable (D n) :=
    Finset.measurable_sum Finset.univ (fun i _ => by
      simpa only [Real.norm_eq_abs] using Measurable.norm ((hdata n).2.2.2.1 i))
  have hd (n : ℕ) (q : P) : 0 ≤ D n q ∧ D n q ≤ 4*B := by
    refine ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
    have hframe (i : Fin 4) : g.tensor q (metricFrame g q i) (metricFrame g q i) = 1 := by
      let e := CFCMetricReadout.originalMetricONB g q
      have hs : inner ℝ (e i) (e i) = 1 := by
        rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one i,one_pow]
      dsimp only [e] at hs
      rw [CFCMetricReadout.originalMetricONB_full_value] at hs
      exact hs
    refine (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 4) _ =>
      hderB n q (metricFrame g q i) (hframe i))).trans ?_
    simp
  have hp (q : P) : ∀ᶠ n in atTop, θ n q = 1 ∧ D n q = 0 := by
    filter_upwards [hgerm q, tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (max (readTime false q) (readTime true q)))] with n hn hle
    refine ⟨hn.eq_of_nhds,?_⟩
    have he : mvfderiv (𝓡 4) (θ n) q = 0 := by
      apply (hcut n).2.2.2.2 q
      intro e h
      have ht : readTime e q < (n : ℝ) := by
        cases e
        · exact (le_max_left _ _).trans_lt hle
        · exact (le_max_right _ _).trans_lt hle
      linarith [h.2.1]
    simp only [D, he, zero_apply, abs_zero, Finset.sum_const_zero]
  let err := fun n q => (D n q) ^ 2 * H q
  have hbnd (n : ℕ) (q : P) : ‖err n q‖ ≤ (4*B)^2 * H q := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ err n q from mul_nonneg (sq_nonneg _) (hH _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd n q).1 (hd n q).2 2) (hH q)
  have hm (n : ℕ) : AEStronglyMeasurable (err n) μ :=
    ((hD n).pow_const 2).aestronglyMeasurable.mul hi.1
  have hI (n : ℕ) : Integrable (err n) μ :=
    (hi.const_mul ((4*B)^2)).mono' (hm n) (ae_of_all μ (hbnd n))
  have hs : Tendsto (fun n => ∫ q, err n q ∂μ) atTop (𝓝 (∫ _q, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := err) (fun q => (4*B)^2 * H q)
      hm (hi.const_mul _) (fun n => ae_of_all μ (hbnd n)) ?_
    filter_upwards with q
    apply tendsto_const_nhds.congr'
    filter_upwards [hp q] with n hn
    simp [err,hn.2]
  rw [integral_zero] at hs
  let fθ := fun n q => θ n q ^ 2 * f q
  refine takeLimit μ f hfm hf fθ (fun n q => mul_nonneg (sq_nonneg _) (hf q)) ?_
    (fun n => Z + 640 * (2 * (∫ q, err n q ∂μ))) Z ?_ ?_
  · intro q
    filter_upwards [hp q] with n hn
    simp [fθ,hn.1]
  · simpa using (tendsto_const_nhds (x := Z)).add
      ((tendsto_const_nhds (x := (640:ℝ))).mul ((tendsto_const_nhds (x := (2:ℝ))).mul hs))
  intro n
  let K₀ := tsupport (θA n)
  have hK₀ : IsCompact K₀ := (hdata n).2.1
  obtain ⟨C,hC,hcap⟩ := hbound (4+n)
  have htC (q : P) : θ n q ^ 2 * H q ≤ C := by
    by_cases h : q.val ∈ K₀
    · have hl : q.val ∈ originalCompletionCompactBody disk (4+n) := by
        by_contra hq
        obtain ⟨e,z,ht,he⟩ := original_completion_outside_compact_body_on_original_open_end G
          (4+n) (by positivity) q hq
        apply not_lt_of_ge ((hdata n).2.2.2.2 e z ?_) ht
        rwa [he]
      have hb' : θ n q ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (hb n q).1 (hb n q).2 2
      exact (mul_le_of_le_one_left (hH q) hb').trans (hcap q hl)
    · rw [show θ n q = 0 from image_eq_zero_of_notMem_tsupport (f := θA n) h]
      simpa using hC
  obtain ⟨ψ,hψ,hnear,hpt,hgInt,hgLim⟩ := actual_compact_axis_capacity S hGeom hTan K₀ hK₀
  let p := fun (k : ℕ) (q : P) => ψ k q.val
  have hsm (k : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (p k) :=
    (hψ k).1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen))
  let dg := fun k q => (gradDensity g (p k) q).toReal
  have hdm (k : ℕ) : AEMeasurable (gradDensity g (p k)) μ :=
    (gradDensity_measurable g hTan _ (hsm k)).aemeasurable
  have hdg (k : ℕ) : Integrable (dg k) μ :=
    integrable_toReal_of_lintegral_ne_top (hdm k) (hgInt k)
  have hg : Tendsto (fun k => ∫ q, dg k q ∂μ) atTop (𝓝 0) := by
    have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgLim
    rw [ENNReal.toReal_zero] at hlim
    refine hlim.congr (fun k => ?_)
    exact (integral_toReal (hdm k) (ae_of_all μ (fun q => ENNReal.ofReal_lt_top))).symm
  let r := fun k q => 2 * (err n q + C * dg k q)
  have hn (k : ℕ) : Integrable (r k) μ := ((hI n).add ((hdg k).const_mul C)).const_mul 2
  have hr : Tendsto (fun k => ∫ q, r k q ∂μ) atTop (𝓝 (2 * ∫ q, err n q ∂μ)) := by
    have hh := (tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := ∫ q, err n q ∂μ)).add ((tendsto_const_nhds (x := C)).mul hg))
    rw [mul_zero,add_zero] at hh
    refine hh.congr fun k => ?_
    unfold r
    rw [integral_const_mul,integral_add (hI n) ((hdg k).const_mul C),integral_const_mul]
  refine takeLimit μ (fθ n) (((hθm n).pow_const 2).mul hfm)
    (fun q => mul_nonneg (sq_nonneg _) (hf _)) (fun k q => (θ n q * p k q)^2 * f q)
    (fun k q => mul_nonneg (sq_nonneg _) (hf q)) ?_
    (fun k => Z + 640 * (∫ q, r k q ∂μ)) _
    ((tendsto_const_nhds (x := Z)).add ((tendsto_const_nhds (x := (640:ℝ))).mul hr)) ?_
  · intro q
    filter_upwards [hpt q] with k hk
    change p k q = 1 at hk
    simp only [fθ,hk,mul_one]
  intro k
  let χ := θ n * p k
  have hχ : HasCompactSupport χ := by
    let L := K₀ ∩ tsupport (ψ k)
    have hl : IsCompact L := hK₀.inter_right isClosed_closure
    have hs : L ⊆ Set.range (Subtype.val : P → Completion.Ambient disk) := by
      intro x hx
      have hx' : x ∉ range (Completion.surfaceMap disk) := by
        intro he
        have hz : ψ k =ᶠ[𝓝 x] (0 : Completion.Ambient disk → ℝ) := hnear k x ⟨hx.1,he⟩
        exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx.2
      exact ⟨⟨x,hx'⟩,rfl⟩
    have hk : IsCompact ((Subtype.val : P → Completion.Ambient disk) ⁻¹' L) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hl hs
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    intro q hq
    change θ n q * p k q ≠ 0 at hq
    exact ⟨subset_tsupport (θA n) (show θ n q ≠ 0 from left_ne_zero_of_mul hq),
      subset_tsupport (ψ k) (show p k q ≠ 0 from right_ne_zero_of_mul hq)⟩
  have hχsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    (show ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (θ n) from (hcut n).1).mul (hsm k)
  refine htest χ hχsm hχ ?_ (r k) (hn k) ?_
  · intro q
    have hpq : 0 ≤ p k q ∧ p k q ≤ 1 := (hψ k).2 q.val
    exact ⟨mul_nonneg (hb n q).1 hpq.1,mul_le_one₀ (hb n q).2 hpq.1 hpq.2⟩
  intro q i
  have hder := mvfderiv_mul ((hcut n).1.mdifferentiableAt (x := q) (by simp))
    ((hsm k).mdifferentiableAt (x := q) (by simp))
  have he' : dg k q = ∑ i : Fin 4, (mvfderiv (𝓡 4) (p k) q (metricFrame g q i)) ^ 2 :=
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change mvfderiv (𝓡 4) (θ n * p k) q = _ at hder
  have hd' : |mvfderiv (𝓡 4) (θ n) q (metricFrame g q i)| ≤ D n q :=
    Finset.single_le_sum (f := fun j : Fin 4 => |mvfderiv (𝓡 4) (θ n) q (metricFrame g q j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hg' : (mvfderiv (𝓡 4) (p k) q (metricFrame g q i)) ^ 2 ≤ dg k q := by
    rw [he']
    exact Finset.single_le_sum (f := fun j : Fin 4 =>
      (mvfderiv (𝓡 4) (p k) q (metricFrame g q j)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold χ
  simp only [hder,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact errorDerivative _ _ _ _ _ _ _ _ ((hψ k).2 q.val) (hH q) (htC q) hd' hg'

theorem the_same_actual_cartan_variation_has_its_complete_axis_curl_estimate :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (b : ASDAdjoint.CovariantTensor E 1),
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = z • w) →
    ∀ (Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    let Core := ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
    let jt := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
    let phys := fun (t : Core) => (fun q => φ q • t.val.val q : ASDAdjoint.CovariantTensor E 1)
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ (t : Core) (y : Ah), y.val = jt t → (∀ q, Comm (phys t) q) →
    ∀ C₀ C₁ : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E U.val.val C₀ →
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val (phys t)) C₁ →
      let D := readOriginalFullCurvature S (C₁ - C₀)
      Integrable (fun q => ‖D q‖ ^ 2) μ ∧
      (∫ q, ‖D q‖ ^ 2 ∂μ) ≤ 8 * ‖L₀ y‖ ^ 2 ∧
      ((∀ a : P, @Measurable P (ad →L[ℝ] ad) (borel P) (borel (ad →L[ℝ] ad))
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) → MemLp D 2 μ) := by
  intro K disk ν omega S hν hGeom G P μ E g m φ Dref Aref ad basis Adj Tan TanMap fixedTan
    hTan hWeight a U b hrep hA jAxis hJ Ah Y L₀ hr Core jt phys Comm t y hy hc C₀ C₁ hC₀ hC₁ Dread
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := originalFiberSmooth E
  let J := S.adjoint
  let V := ASDAdjoint.Fiber E
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  let Two := ASDClosedGraph.TwoForm E
  let plus := ASDClosedGraph.selfDualPart E g
  let read := readOriginalFullCurvature S
  let D := C₁ - C₀
  let T := t.val.val
  let v := phys t
  have ht : CovariantSobolev.SmoothTensor ad T := t.val.property.1
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  have hφ (q : P) : 0 < φ q ∧ φ q ≤ 1 := hWeight.1.2.1 q
  have hv : CovariantSobolev.SmoothTensor ad v := smooth_smul_fun E J φ hφsm T ht
  obtain ⟨Ap,hAp⟩ := correctedSmoothSU2 E J U v hv
  have hAp' : ASDClosedGraph.CurvatureRepresents E Ap.val.val C₁ := by rw [hAp]; exact hC₁
  have hAff : ASDAdjoint.addToConnection E U.val.val v =
      CobordismPerturbations.nativeAffineFamily S b v 1 := by
    simp only [hA,CobordismPerturbations.nativeAffineFamily,one_smul]
    apply CovariantDerivative.ext
    funext σ q
    apply ContinuousLinearMap.ext
    intro u
    rw [ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply,
      ASDAdjoint.addToConnection_apply]
    simp only [Pi.add_apply,ContinuousMultilinearMap.add_apply]
    let B := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change Aref.val.val σ q u + B (b q (fun _ => u)) (σ q) +
        B (v q (fun _ => u)) (σ q) =
      _ + B (b q (fun _ => u) + v q (fun _ => u)) (σ q)
    rw [map_add,ContinuousLinearMap.add_apply,add_assoc]
  have hC := hC₁
  change ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val v) C₁ at hC
  rw [hAff] at hC
  have hrow := @KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow.the_actual_cartan_curvature_increment_reads_the_closed_second_row
    K disk ν omega S hGeom hWeight a U b hrep hA jAxis hJ Ah Y L₀ hr t y hy hc 1 C₀ C₁ hC₀ hC
  rw [one_smul] at hrow
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q basis
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hcont (A : ASDConfiguration.SmoothSU2Connection E) (F : Two)
      (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
      Continuous (fun q : P => ‖read F q‖) := by
    let M := ad
    let T := fun q => (F q).toContinuousMultilinearMap
    have hT := actual_reference_curvature_is_smooth E J A F hF
    have hRead := hread F
    rw [continuous_iff_continuousAt]
    intro a
    let c := extChartAt (𝓡 4) a
    let e := trivializationAt M V a
    let bF := stdOrthonormalBasis ℝ M
    have hsource : a ∈ c.source := mem_extChartAt_source a
    have hbase : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt M V a
    have hOpen : IsOpen (AdjointTensorChartReadout.chartDomain E J a) := by
      change IsOpen (c.target ∩ c.symm ⁻¹' e.baseSet)
      exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 4) a) e.open_baseSet
    have hDomain {q : P} (hq : q ∈ c.source) (he : q ∈ e.baseSet) :
        c q ∈ AdjointTensorChartReadout.chartDomain E J a := by
      refine ⟨c.map_source hq, ?_⟩
      change c.symm (c q) ∈ e.baseSet
      rwa [c.left_inv hq]
    have hAt := hDomain hsource hbase
    have hs := AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT
    have hlocal := ((hs.continuousOn (c a) hAt).continuousAt (hOpen.mem_nhds hAt)).norm
    apply (hlocal.comp (continuousAt_extChartAt (I := 𝓡 4) a)).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hsource, e.open_baseSet.mem_nhds hbase]
      with q hq he
    have h := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF basis T (c q) (hDomain hq he)
    rw [c.left_inv hq] at h
    exact (congrArg norm (hRead q)).trans h.symm
  have hadd (q : P) (A B : Two) : read (A+B) q = read A q + read B q := by
    rw [hread,hread,hread]
    exact map_add (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsub (q : P) (A B : Two) : read (A-B) q = read A q - read B q := by
    rw [hread,hread,hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsd (A B : Two) : plus (A+B) = plus A + plus B := by
    funext q
    have hh : ASDGeometry.hodgeAt G g q (A q + B q) =
        ASDGeometry.hodgeAt G g q (A q) + ASDGeometry.hodgeAt G g q (B q) := by
      apply ContinuousAlternatingMap.ext
      intro w
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.add_apply, smul_add,
        Finset.sum_add_distrib]
    change (1/2 : ℝ) • ((A q + B q) + ASDGeometry.hodgeAt G g q (A q + B q)) = _
    rw [hh,add_add_add_comm,smul_add] <;> rfl
  have hD : Measurable (fun q : P => ‖read D q‖ ^ 2) := by
    have hm : CovariantSobolev.SmoothTensor ad (-v) := by
      have he : -v = fun q => (-1:ℝ) • v q := by
        funext q
        apply ContinuousMultilinearMap.ext
        intro w
        change -(v q w) = (-1 : ℝ) • v q w
        exact (neg_one_smul ℝ (v q w)).symm
      rw [he]
      exact smooth_smul_fun E J (fun _ => -1) contMDiff_const v hv
    obtain ⟨Am,hAm⟩ := correctedSmoothSU2 E J U (-v) hm
    obtain ⟨Cm,hCm⟩ := original_reference_has_its_curvature E Am
    have hsym : Cm = C₀ - D := by
      have hm' := hCm
      rw [hAm] at hm'
      have he : -v = fun q => (-1:ℝ) • v q := by
        funext q
        apply ContinuousMultilinearMap.ext
        intro w
        change -(v q w) = (-1 : ℝ) • v q w
        exact (neg_one_smul ℝ (v q w)).symm
      rw [he] at hm'
      funext q
      apply ContinuousAlternatingMap.ext
      intro w
      have h := cutoffStep S U jAxis hJ v hv hc (fun _ => -1)
        contMDiff_const C₀ C₁ Cm hC₀ hC₁ hm' q (w 0) (w 1)
      have hw : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
      rw [hw,mvfderiv_const,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,
        zero_smul,zero_smul,sub_zero,add_zero,neg_one_smul] at h
      change Cm q w = C₀ q w - (C₁ q w - C₀ q w)
      exact (sub_eq_iff_eq_add.mp h).trans (by abel)
    have hps : C₁ = C₀ + D := by unfold D; abel
    have hrs (q : P) : ‖read C₁ q‖ ^ 2 + ‖read Cm q‖ ^ 2 =
        2 * (‖read C₀ q‖ ^ 2 + ‖read D q‖ ^ 2) := by
      rw [hps,hsym,hadd q C₀ D,hsub q C₀ D]
      exact parallelogram_law_with_norm ℝ _ _
    apply Continuous.measurable
    apply ((((hcont Ap C₁ hAp').pow 2).add ((hcont Am Cm hCm).pow 2)).div_const 2 |>.sub
      ((hcont U C₀ hC₀).pow 2)).congr
    intro q
    change (‖read C₁ q‖ ^ 2 + ‖read Cm q‖ ^ 2) / 2 - ‖read C₀ q‖ ^ 2 = ‖read D q‖ ^ 2
    rw [hrs q]
    ring
  let J₀ : Lp ActualReadVector 2 μ := (WithLp.ofLp (L₀ y).val).2.ofLp 0
  let e := fun q => ‖J₀ q‖ ^ 2
  have hej : Integrable e μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp J₀).aestronglyMeasurable).mp (Lp.memLp J₀)
  have hJ₀ : ‖J₀‖ ≤ ‖L₀ y‖ :=
    (PiLp.norm_apply_le (WithLp.ofLp (L₀ y).val).2 (0 : Fin (m-1+1))).trans
      (WithLp.norm_snd_le _ (L₀ y).val)
  have hend : (∫ q, e q ∂μ) ≤ ‖L₀ y‖ ^ 2 := by
    have heq : (∫ q, e q ∂μ) = ‖J₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,e]
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) hJ₀ 2
  have hE : ∀ᵐ q ∂μ, ‖read (plus D) q‖ ^ 2 ≤ e q := by
    have he : plus D = plus C₁ - plus C₀ := by
      apply eq_sub_iff_add_eq.mpr
      rw [← hsd,show D + C₀ = C₁ by unfold D; abel]
    filter_upwards [hrow] with q hrq
    have hu : φ q • J₀ q = read (plus C₁) q - read (plus C₀) q := hrq
    rw [he,hsub,← hu,norm_smul,Real.norm_eq_abs,abs_of_pos (hφ q).1]
    exact pow_le_pow_left₀ (mul_nonneg (hφ q).1.le (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hφ q).2) 2
  let jt0 := CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0
  let H := fun q => ‖jt0 q‖ ^ 2
  have hm0 : MemLp jt0 2 μ := t.val.property.2 (0 : Fin (m+1))
  have hH : Integrable H μ :=
    (memLp_two_iff_integrable_sq_norm hm0.aestronglyMeasurable).mp hm0
  have hloc (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : P, q.val ∈ originalCompletionCompactBody disk a → H q ≤ C := by
    obtain ⟨M,hM,hbound⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 1 T ht t.property a 0
    exact ⟨M^2,sq_nonneg _,fun q h => pow_le_pow_left₀ (norm_nonneg _) (hbound q h).1 2⟩
  have hvalue (q : P) (i : Fin 4) : ‖v q ![metricFrame g q i]‖ ^ 2 ≤ H q := by
    have hq : ‖T q ![metricFrame g q i]‖ ^ 2 ≤ H q := by
      unfold H jt0
      rw [zero_jet_is_coefficient E J g Dref.val T q,coefficient_readout E J g T q]
      rw [CFCMetricReadout.originalTensorReadout_norm_sq ad g q basis
        (CFCMetricReadout.originalMetricONB g q) (T q)]
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun w : Fin 1 → Fin 4 =>
          ‖physicalTensor g q (T q) (fun j => CFCMetricReadout.originalMetricONB g q (w j))‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ![i])
      simpa only [CFCMetricReadout.originalMetricONB_full_value, physicalTensor_apply,
        show (fun j : Fin 1 => ((toNative g q).symm (metricFrame g q (![i] j))).val) = ![metricFrame g q i] by
          funext j; fin_cases j; rfl] using h
    change ‖φ q • T q ![metricFrame g q i]‖ ^ 2 ≤ H q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hφ q).1]
    exact (pow_le_pow_left₀ (mul_nonneg (hφ q).1.le (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hφ q).2) 2).trans hq
  have hcon (W : Two) (q : P) : ‖read (plus W) q‖ ≤ ‖read W q‖ := by
    have h := original_weak_selfdual_readout E J g W q
    have hu := projectedRead_contracts (metricOrientationSign_norm G q) 0
      ASDDomains.coefficientDimension (read W q)
    exact (congrArg norm h).le.trans hu
  have htst : Integrable (fun q => ‖read D q‖ ^ 2) μ ∧
      (∫ q, ‖read D q‖ ^ 2 ∂μ) ≤ 8 * (∫ q, e q ∂μ) := by
    refine exhaust S hGeom hTan (fun q => ‖read D q‖ ^ 2) H hD (fun _ => sq_nonneg _)
      hH (fun _ => sq_nonneg _) hloc _ ?_
    intro χ hχ hK hb r hri hrg
    obtain ⟨Ap',Am',C₀',Cp,Cm,hAp',_,hz,hCp,_,_,_,_,_,hcd,hce,hInt⟩ :=
      @KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity.the_actual_compact_cartan_correction_has_its_exact_symmetric_stokes_identity
        K disk ν omega S hν hGeom U jAxis hJ v hv hc χ hχ hK
    have heq := curvature_unique E U.val.val C₀' C₀ hz hC₀
    subst C₀'
    let Pχ := Cp - C₀
    let W : Two := fun q => Pχ q - χ q • D q
    have hw (q : P) (X Z : Tan q) :
        W q ![X,Z] = mvfderiv (𝓡 4) χ q X • v q ![Z] - mvfderiv (𝓡 4) χ q Z • v q ![X] := by
      rw [hAp'] at hCp
      have hs := cutoffStep S U jAxis hJ v hv hc χ hχ C₀ C₁ Cp hC₀ hC₁ hCp q X Z
      change (Cp q ![X,Z] - C₀ q ![X,Z]) - χ q • (C₁ q ![X,Z] - C₀ q ![X,Z]) = _
      rw [hs]
      abel
    have he (q : P) : Pχ q = χ q • D q + W q := by unfold W; abel
    have hpe (q : P) : plus Pχ q = χ q • plus D q + plus W q := by
      have hq := he q
      have hh : ASDGeometry.hodgeAt G g q (Pχ q) =
          χ q • ASDGeometry.hodgeAt G g q (D q) + ASDGeometry.hodgeAt G g q (W q) := by
        let Y : Two := fun p => χ p • D p + W p
        have hy' (w : Fin 2 → Tan q) : Y q w = χ q • D q w + W q w := rfl
        rw [hq]
        apply ContinuousAlternatingMap.ext
        intro z
        change ASDGeometry.hodgeAt G g q (Y q) z =
          χ q • ASDGeometry.hodgeAt G g q (D q) z + ASDGeometry.hodgeAt G g q (W q) z
        simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smulRight_apply,hy',smul_add,Finset.sum_add_distrib,Finset.smul_sum,
          smul_smul,mul_assoc,mul_left_comm,mul_comm]
      change (1 / 2 : ℝ) • (Pχ q + ASDGeometry.hodgeAt G g q (Pχ q)) =
        χ q • ((1 / 2 : ℝ) • (D q + ASDGeometry.hodgeAt G g q (D q))) +
          (1 / 2 : ℝ) • (W q + ASDGeometry.hodgeAt G g q (W q))
      rw [hh,hq]
      apply ContinuousAlternatingMap.ext
      intro z
      change (1 / 2 : ℝ) • ((χ q • D q z + W q z) +
          (χ q • ASDGeometry.hodgeAt G g q (D q) z + ASDGeometry.hodgeAt G g q (W q) z)) =
        χ q • ((1 / 2 : ℝ) • (D q z + ASDGeometry.hodgeAt G g q (D q) z)) +
          (1 / 2 : ℝ) • (W q z + ASDGeometry.hodgeAt G g q (W q) z)
      simp only [smul_add, smul_smul, mul_comm] <;> abel
    have readEq (q : P) (A B C : Two) (h : A q = χ q • B q + C q) :
        read A q = χ q • read B q + read C q := by
      rw [hread,hread,hread,h]
      exact (map_add (R q) (χ q • (B q).toContinuousMultilinearMap) (C q).toContinuousMultilinearMap).trans
        (congrArg (· + R q (C q).toContinuousMultilinearMap)
          (map_smul (R q) (χ q) (B q).toContinuousMultilinearMap))
    have hrw (q : P) : ‖read W q‖ ^ 2 ≤ 64 * r q := by
      have hcomponent (i j : Fin 4) :
          ‖mvfderiv (𝓡 4) χ q (metricFrame g q i) • v q ![metricFrame g q j]‖ ^ 2 ≤ r q := by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        exact (mul_le_mul_of_nonneg_left (hvalue q j) (sq_nonneg _)).trans (hrg q i)
      rw [hread,CFCMetricReadout.originalTensorReadout_norm_sq ad g q basis
        (CFCMetricReadout.originalMetricONB g q) (W q).toContinuousMultilinearMap]
      refine le_trans (b := ∑ _w : Fin 2 → Fin 4, 4 * r q) (Finset.sum_le_sum ?_) ?_
      · intro w _
        let X := metricFrame g q (w 0)
        let Z := metricFrame g q (w 1)
        have htuple : (fun j => metricFrame g q (w j)) = ![X,Z] := by
          funext j; fin_cases j <;> rfl
        simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply]
        change ‖W q (fun j => metricFrame g q (w j))‖ ^ 2 ≤ _
        rw [htuple,hw]
        refine (sq_sub _ _).trans ?_
        exact (add_le_add (mul_le_mul_of_nonneg_left (hcomponent (w 0) (w 1)) (by norm_num : (0:ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left (hcomponent (w 1) (w 0)) (by norm_num : (0:ℝ) ≤ 2))).trans
          (le_of_eq (by ring))
      · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
        norm_num [nsmul_eq_mul]
        <;> linarith
    have hu := transfer μ (fun q => χ q ^ 2 * ‖read D q‖ ^ 2)
      (fun q => ‖read Pχ q‖ ^ 2) (fun q => ‖read (plus Pχ) q‖ ^ 2) e (fun q => 64 * r q)
      ((hχ.continuous.measurable.pow_const 2).mul hD)
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hcd hce hInt hej (hri.const_mul 64)
    have hlo (q : P) : χ q ^ 2 * ‖read D q‖^2 ≤ 2 * ‖read Pχ q‖^2 + 2 * (64 * r q) := by
      have hu' : χ q • read D q = read Pχ q - read W q :=
        eq_sub_iff_add_eq.mpr (readEq q Pχ D W (he q)).symm
      have ht' := sq_sub (read Pχ q) (read W q)
      rw [← hu',norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at ht'
      exact ht'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrw q) (by norm_num)))
    have hhi : ∀ᵐ q ∂μ, ‖read (plus Pχ) q‖^2 ≤ 2 * e q + 2 * (64 * r q) := by
      filter_upwards [hE] with q heq'
      rw [readEq q (plus Pχ) (plus D) (plus W) (hpe q)]
      refine (sq_add _ _).trans ?_
      have h₁ : ‖χ q • read (plus D) q‖^2 ≤ e q := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb q).1]
        exact (pow_le_pow_left₀ (mul_nonneg (hb q).1 (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (hb q).2) 2).trans heq'
      have h₂ := (pow_le_pow_left₀ (norm_nonneg _) (hcon W q) 2).trans (hrw q)
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    obtain ⟨hmi,hbi⟩ := hu hlo hhi
    rw [integral_const_mul] at hbi
    exact ⟨hmi,hbi.trans (le_of_eq (by ring))⟩
  refine ⟨htst.1,htst.2.trans (mul_le_mul_of_nonneg_left hend (by norm_num)),?_⟩
  intro hAdj
  have hmeas (A : ASDConfiguration.SmoothSU2Connection E) (F : Two)
      (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) : Measurable (read F) := by
    let W := fun q => (F q).toContinuousMultilinearMap
    have hs := actual_reference_curvature_is_smooth E J A F hF
    have hh := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 2 W hs (fun _ => 1) measurable_const 0
    have he : CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) W 0 = read F :=
      funext (zero_jet_is_coefficient E J g Dref.val W)
    rw [he] at hh
    have hB : @Measurable P ActualReadVector (borel P) (borel ActualReadVector) (read F) := hh
    rw [← BorelSpace.measurable_eq (α := ActualReadVector)] at hB
    exact hB
  have hme : Measurable Dread := by
    have he : Dread = fun q => read C₁ q - read C₀ q := funext fun q => hsub q C₁ C₀
    rw [he]
    exact (hmeas Ap C₁ hAp').sub (hmeas U C₀ hC₀)
  exact (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr htst.1

end KnotHolonomy.ProofExecution20261113.OriginalCartanVariationHasItsActualAxisExhaustion
