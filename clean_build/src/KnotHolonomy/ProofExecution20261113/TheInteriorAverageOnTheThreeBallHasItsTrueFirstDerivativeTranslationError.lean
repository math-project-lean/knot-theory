import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError

universe u

open scoped Convolution

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev unitBall := Metric.ball (0 : Space) 1
private abbrev μ : Measure Space := volume.restrict unitBall
private abbrev timeSet := Set.Ioc (0 : ℝ) 1
private abbrev timeVolume : Measure ℝ := volume.restrict timeSet

private lemma dimension : Module.finrank ℝ Space = 3 := by
  simp [Space]

private lemma cont_integrable_ball {W : Type*} [NormedAddCommGroup W] {F : Space → W}
    (h : Continuous F) : Integrable F μ :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma norm_ball {x : Space} (h : x ∈ unitBall) : ‖x‖ < 1 := by
  simpa [unitBall] using h

private lemma affine_integral_le {f : Space → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 3 / 4 ≤ a) (b : Space) (hball : MapsTo (fun z => b + a • z) unitBall unitBall) :
    (∫ z, f (b + a • z) ∂μ) ≤ 4 * ∫ z, f z ∂μ := by
  have ha₀ : 0 < a := by linarith
  let D : Space →L[ℝ] Space := a • ContinuousLinearMap.id ℝ Space
  have hderiv (z : Space) : HasFDerivAt (fun x => b + a • x) D z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a).const_add b
  have hinj : Function.Injective (fun z : Space => b + a • z) := by
    intro u v huv
    have h : a • u = a • v := add_left_cancel huv
    simpa [smul_smul, ha₀.ne'] using congrArg (fun z : Space => a⁻¹ • z) h
  have hdet : |D.det| = a ^ 3 := by
    change |(a • LinearMap.id (R := ℝ) (M := Space)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id, dimension, mul_one, abs_of_nonneg (by positivity)]
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul (s := unitBall) (volume : Measure Space)
    Metric.isOpen_ball.measurableSet (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn f
  simp_rw [hdet, smul_eq_mul, integral_const_mul] at hsub
  have hbound := setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀)
    (Filter.Eventually.of_forall hball.image_subset)
  rw [hsub, mul_comm] at hbound
  have hle := (le_div_iff₀ (pow_pos ha₀ 3)).mpr hbound
  have ha3 : (1 / 4 : ℝ) ≤ a ^ 3 := by
    refine le_trans (show (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (3 : ℕ) by norm_num) ?_
    exact pow_le_pow_left₀ (by norm_num) ha _
  rw [div_eq_inv_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) ha3)
    (integral_nonneg hf₀))

private def movingPoint (r t : ℝ) (y x : Space) : Space := x + t • (r • (x - y) - x)

private lemma line_shift_estimate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {F : Space → W} (hF : ContDiff ℝ 1 F)
    {ε r : ℝ} (hr : 3 / 4 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) (hfit : r * (1 + ε) < 1)
    {y : Space} (hy : y ∈ Metric.ball 0 ε) :
    (∫ x, ‖F (r • (x - y)) - F x‖ ∂μ) ≤
      4 * (1 - r + ε) * ∫ z, ‖fderiv ℝ F z‖ ∂μ := by
  have hr₀ : 0 ≤ r := by linarith
  have hy' : ‖y‖ < ε := by simpa using hy
  let D := fderiv ℝ F
  let k := fun (x : Space) (t : ℝ) => ‖D (movingPoint r t y x)‖
  have hD : Continuous D := hF.continuous_fderiv (by norm_num)
  have hDn : Continuous (fun z => ‖D z‖) := hD.norm
  have hk : Continuous (Function.uncurry k) := by
    have hh : Continuous (fun p : Space × ℝ => movingPoint r p.2 y p.1) := by
      unfold movingPoint
      fun_prop
    exact hDn.comp hh
  have hprod : Integrable (Function.uncurry k) (μ.prod timeVolume) := by
    rw [μ, timeVolume, Measure.prod_restrict]
    exact (hk.continuousOn.integrableOn_compact ((isCompact_closedBall (0 : Space) 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self)
  have hinner : Integrable (fun t => ∫ x, k x t ∂μ) timeVolume :=
    hprod.integral_prod_right
  have htime : timeVolume.real univ = 1 := by
    simp [timeVolume, measureReal_def, Real.volume_Ioc]
  have hL : 0 ≤ 1 - r + ε := by linarith
  have hdx (x : Space) (hx : x ∈ unitBall) : ‖r • (x - y) - x‖ ≤ 1 - r + ε := by
    have he : r • (x - y) - x = (r - 1) • x - r • y := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [he]
    have hh₁ : (1 - r) * ‖x‖ ≤ 1 - r :=
      mul_le_of_le_one_right (by linarith) (norm_ball hx).le
    have hh₂ : r * ‖y‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hy'.le hr₀).trans (mul_le_of_le_one_left hε.le hr₁.le)
    calc
      _ ≤ ‖(r - 1) • x‖ + ‖r • y‖ := norm_sub_le _ _
      _ = (1 - r) * ‖x‖ + r * ‖y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr₁.le),
          abs_of_nonneg hr₀, neg_sub]
      _ ≤ _ := add_le_add hh₁ hh₂
  have hpt (x : Space) (hx : x ∈ unitBall) :
      ‖F (r • (x - y)) - F x‖ ≤ (1 - r + ε) * ∫ t, k x t ∂timeVolume := by
    let v := r • (x - y) - x
    have hpath (t : ℝ) : HasDerivAt (fun s => movingPoint r s y x) v t := by
      simpa [movingPoint, v] using HasDerivAt.const_add x ((hasDerivAt_id t).smul_const v)
    have hdF (t : ℝ) : HasDerivAt (fun s => F (movingPoint r s y x)) (D (movingPoint r t y x) v) t :=
      (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hpath t)
    have hc : Continuous (fun t => D (movingPoint r t y x) v) := by
      unfold movingPoint
      fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdF t)
      (hc.intervalIntegrable (μ := volume) 0 1)
    have hFTC' : (∫ t, D (movingPoint r t y x) v ∂timeVolume) = F (r • (x - y)) - F x := by
      simpa [timeVolume, intervalIntegral.integral_of_le zero_le_one, movingPoint, v] using hFTC
    rw [← hFTC']
    calc
      _ ≤ ∫ t, ‖D (movingPoint r t y x) v‖ ∂timeVolume := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (1 - r + ε) * k x t ∂timeVolume := by
        refine setIntegral_mono_on (hc.norm.intervalIntegrable 0 1).1 ?_ measurableSet_Ioc (fun t _ => ?_)
        · have hh : Continuous (fun t => movingPoint r t y x) := by
            unfold movingPoint
            fun_prop
          have hkx : Continuous (k x) := hDn.comp hh
          exact ((continuous_const.mul hkx).intervalIntegrable 0 1).1
        · refine ((D (movingPoint r t y x)).le_opNorm v).trans ?_
          change ‖D (movingPoint r t y x)‖ * ‖v‖ ≤ (1 - r + ε) * ‖D (movingPoint r t y x)‖
          rw [mul_comm (1 - r + ε)]
          exact mul_le_mul_of_nonneg_left (hdx x hx) (norm_nonneg (D (movingPoint r t y x)))
      _ = _ := integral_const_mul _ _
  have hbound (t : ℝ) (ht : t ∈ timeSet) :
      (∫ x, k x t ∂μ) ≤ 4 * ∫ z, ‖D z‖ ∂μ := by
    let a := 1 - t + t * r
    let b := -(t * r) • y
    have ha : 3 / 4 ≤ a := by
      dsimp [a]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hr₁.le)]
    have he (x : Space) : movingPoint r t y x = b + a • x := by
      simp only [movingPoint, a, b, smul_sub, sub_smul, add_smul, one_smul, mul_smul,
        neg_smul]; abel
    have hmap : MapsTo (fun z => b + a • z) unitBall unitBall := by
      intro x hx
      change b + a • x ∈ unitBall
      rw [← he]
      have hstart : ‖x‖ < 1 := norm_ball hx
      have hend : ‖r • (x - y)‖ < 1 := by
        rw [norm_smul_of_nonneg hr₀]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr₀).trans_lt
          ((mul_le_mul_of_nonneg_left (add_le_add hstart.le hy'.le) hr₀).trans_lt hfit)
      have hlin : movingPoint r t y x = (1 - t) • x + t • (r • (x - y)) := by
        simp only [movingPoint, smul_sub, sub_smul, one_smul]; abel
      rw [Metric.mem_ball, dist_zero_right, hlin]
      calc
        _ ≤ ‖(1 - t) • x‖ + ‖t • (r • (x - y))‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖r • (x - y)‖ := by
          rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1.le]
        _ < (1 - t) * 1 + t * 1 := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hstart.le (sub_nonneg.mpr ht.2)) (mul_lt_mul_of_pos_left hend ht.1)
        _ = 1 := by ring
    simp only [k, he]
    exact affine_integral_le (cont_integrable_ball hDn) (fun z => norm_nonneg (D z)) ha b hmap
  calc
    _ ≤ ∫ x, (1 - r + ε) * ∫ t, k x t ∂timeVolume ∂μ := by
      refine setIntegral_mono_on (cont_integrable_ball (by fun_prop))
        (hprod.integral_prod_left.const_mul _) Metric.isOpen_ball.measurableSet hpt
    _ = (1 - r + ε) * ∫ t, ∫ x, k x t ∂μ ∂timeVolume := by
      rw [integral_const_mul, integral_integral_swap hprod]
    _ ≤ (1 - r + ε) * ∫ _, (4 * ∫ z, ‖D z‖ ∂μ) ∂timeVolume :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hinner (integrable_const _) measurableSet_Ioc hbound) hL
    _ = _ := by
      rw [integral_const, htime, one_smul]
      ring


private def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Space) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

private abbrev kernel {ε : ℝ} (hε : 0 < ε) : Space → ℝ :=
  (bump ε hε).normed volume

private lemma kernel_zero {ε : ℝ} (hε : 0 < ε) {y : Space} (hy : y ∉ Metric.ball 0 ε) :
    kernel hε y = 0 := by
  by_contra h
  have hs : y ∈ Function.support (kernel hε) := h
  rw [(bump ε hε).support_normed_eq (μ := volume)] at hs
  exact hy hs

private def smoothAverage {ε : ℝ} (hε : 0 < ε) (r : ℝ) (F : Space → Space) (x : Space) : Space :=
  ∫ y, kernel hε y • F (r • (x - y))

private lemma integral_kernel {ε : ℝ} (hε : 0 < ε) :
    (∫ y in Metric.ball (0 : Space) ε, kernel hε y) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => kernel_zero hε)]
  exact (bump ε hε).integral_normed

private lemma average_error {F : Space → Space} (hF : ContDiff ℝ 1 F)
    {ε r : ℝ} (hr : 3 / 4 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) (hfit : r * (1 + ε) < 1)
    (havg : Continuous (smoothAverage hε r F)) :
    (∫ x, ‖smoothAverage hε r F x - F x‖ ∂μ) ≤
      4 * (1 - r + ε) * ∫ z, ‖fderiv ℝ F z‖ ∂μ := by
  let U := Metric.ball (0 : Space) ε
  let ν : Measure Space := volume.restrict U
  let k := fun (x y : Space) => kernel hε y * ‖F (r • (x - y)) - F x‖
  have hρ : Continuous (kernel hε) := (bump ε hε).continuous_normed
  have hc : Continuous (Function.uncurry k) := by
    unfold Function.uncurry k
    have := hF.continuous
    fun_prop
  have hprod : Integrable (Function.uncurry k) (μ.prod ν) := by
    change Integrable (Function.uncurry k) (((volume : Measure Space).restrict unitBall).prod
      ((volume : Measure Space).restrict U))
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall (0 : Space) 1).prod
      (isCompact_closedBall (0 : Space) ε))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hpoint (x : Space) : ‖smoothAverage hε r F x - F x‖ ≤ ∫ y, k x y ∂ν := by
    have hsub : smoothAverage hε r F x - F x =
        ∫ y, kernel hε y • (F (r • (x - y)) - F x) ∂ν := by
      have h₁ : (∫ y, kernel hε y • F (r • (x - y)) ∂ν) = smoothAverage hε r F x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
          rw [kernel_zero hε hy, zero_smul])
      have h₂ : (∫ y, kernel hε y • F x ∂ν) = F x := by
        rw [integral_smul_const, integral_kernel hε, one_smul]
      have h₁i : Integrable (fun y => kernel hε y • F (r • (x - y))) ν := by
        have hh : Continuous (fun y => kernel hε y • F (r • (x - y))) := by
          have := hF.continuous
          fun_prop
        exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) ε)).mono_set
          Metric.ball_subset_closedBall
      have h₂i := ((bump ε hε).integrable_normed (μ := volume)).restrict (s := U)
      have h₂i' : Integrable (fun y => kernel hε y • F x) ν := h₂i.smul_const _
      rw [show (fun y => kernel hε y • (F (r • (x - y)) - F x)) =
          (fun y => kernel hε y • F (r • (x - y)) - kernel hε y • F x) from
        funext fun y => smul_sub _ _ _, integral_sub h₁i h₂i', h₁, h₂]
    rw [hsub]
    calc
      _ ≤ ∫ y, ‖kernel hε y • (F (r • (x - y)) - F x)‖ ∂ν := norm_integral_le_integral_norm _
      _ = _ := by
        simp only [k, norm_smul, Real.norm_of_nonneg ((bump ε hε).nonneg_normed (μ := volume) _)]
  let D : ℝ := 4 * (1 - r + ε) * ∫ z, ‖fderiv ℝ F z‖ ∂μ
  have hρint : Integrable (fun y => kernel hε y * D) ν :=
    ((bump ε hε).integrable_normed (μ := volume)).restrict.mul_const _
  calc
    _ ≤ ∫ x, ∫ y, k x y ∂ν ∂μ :=
      integral_mono (cont_integrable_ball (havg.sub hF.continuous).norm)
        hprod.integral_prod_left hpoint
    _ = ∫ y, ∫ x, k x y ∂μ ∂ν := integral_integral_swap hprod
    _ ≤ ∫ y, kernel hε y * D ∂ν := by
      apply setIntegral_mono_on hprod.integral_prod_right hρint Metric.isOpen_ball.measurableSet
      intro y hy
      change (∫ x, kernel hε y * ‖F (r • (x - y)) - F x‖ ∂μ) ≤ kernel hε y * D
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (line_shift_estimate hF hr hr₁ hε hfit hy)
        ((bump ε hε).nonneg_normed (μ := volume) y)
    _ = _ := by rw [integral_mul_const, integral_kernel hε, one_mul]

private lemma smoothAverage_continuous {F : Space → Space} (hF : ContDiff ℝ 1 F)
    {ε r : ℝ} (hε : 0 < ε) :
    Continuous (smoothAverage hε r F) := by
  let G : Space → Space := fun y => F (r • y)
  have hG : Continuous G := hF.continuous.comp (continuous_const_smul r)
  have hGi : LocallyIntegrable G volume := hG.locallyIntegrable
  have hsmooth := (bump ε hε).hasCompactSupport_normed.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hGi
    ((bump ε hε).contDiff_normed (μ := volume) (n := ⊤))
  have he (x : Space) : smoothAverage hε r F x =
      (G ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] kernel hε) x := by
    unfold smoothAverage
    change (∫ y : Space, kernel hε y • F (r • (x - y))) =
      ∫ y : Space, kernel hε (x - y) • F (r • y)
    simpa using (integral_sub_left_eq_self (fun y : Space => kernel hε (x - y) • F (r • y))
      (volume : Measure Space) x)
  rw [show smoothAverage hε r F = _ from funext he]
  exact hsmooth.continuous

theorem on_the_original_three_ball_the_inward_scaled_smooth_average_has_its_true_translation_error :
  let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let bump := fun (ε : ℝ) (hε : 0 < ε) =>
      (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : E))
    let avg := fun (ε : ℝ) (hε : 0 < ε) (r : ℝ) (f : E → E) (x : E) =>
      ∫ y : E, (bump ε hε).normed volume y • f (r • (x - y))
    ∀ (ε r : ℝ) (hε : 0 < ε), 3 / 4 ≤ r → r < 1 → r * (1 + ε) < 1 →
      ∀ f : E → E, ContDiff ℝ 1 f →
        Continuous (avg ε hε r f) ∧
        (∫ x, ‖avg ε hε r f x - f x‖ ∂μ) ≤ 4 * (1 - r + ε) * ∫ x, ‖fderiv ℝ f x‖ ∂μ := by
  dsimp only
  intro ε r hε hr hr₁ hfit f hf
  have havg := smoothAverage_continuous hf (r := r) hε
  exact ⟨havg, average_error hf hr hr₁ hε hfit havg⟩

end KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
