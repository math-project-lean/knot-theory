import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution
import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section

open MeasureTheory Set Filter
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise Matrix
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeNormalCoordinateRoundMeasure

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B636:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_50c347938767_B636_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B636" then
    IO.FS.withFile "B636_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem sphere_unit (p : S4) : ‖(p : E5)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.property

private theorem sphere_angle_continuous (p : S4) :
    Continuous (fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5)) := by
  have hEq : (fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5)) =
      (fun q : S4 => Real.arccos (inner ℝ (p : E5) (q : E5))) := by
    funext q
    exact (S4NativeRoundGaussianConvolution.original_round_volume_has_uniform_gaussian_mass_and_convolution.1 p q).1
  rw [hEq]
  have hp : Continuous (fun q : S4 => inner ℝ (p : E5) (q : E5)) :=
    (innerSL ℝ (p : E5)).continuous.comp continuous_subtype_val
  exact Real.continuous_arccos.comp hp

private def ambientChart {pole : E5} (L : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E4) (z : E5) : E4 :=
  (1 / 2 : ℝ) • L (stereoToFun pole z)

private theorem ambientChart_differentiable {pole : E5} (hPole : ‖pole‖ = 1)
    (L : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E4) (q : S4) (hq : (q : E5) ≠ pole) :
    DifferentiableAt ℝ (ambientChart L) (q : E5) := by
  have hOpen : IsOpen {z : E5 | innerSL ℝ pole z ≠ 1} :=
    isOpen_ne_fun (innerSL ℝ pole).continuous continuous_const
  have hMem : (q : E5) ∈ {z : E5 | innerSL ℝ pole z ≠ 1} := by
    intro hEq
    exact hq ((inner_eq_one_iff_of_norm_eq_one hPole (sphere_unit q)).mp hEq).symm
  have hStereo : DifferentiableAt ℝ (stereoToFun pole) (q : E5) :=
    ((contDiffOn_stereoToFun (v := pole) (n := ∞)).contDiffAt (hOpen.mem_nhds hMem)).differentiableAt
      (by norm_num)
  exact (L.toContinuousLinearEquiv.differentiableAt.comp _ hStereo).const_smul (1 / 2 : ℝ)

private theorem chosen_stereographic_branch (p : S4) (ρ : ℝ) (hρ : ρ < Real.pi / 2) :
    ∃ (c : Bool) (T : E5 → E4), Function.Injective (sphereMap c) ∧
      ∀ q : S4, InnerProductGeometry.angle (p : E5) (q : E5) < ρ →
        DifferentiableAt ℝ T (q : E5) ∧ sphereMap c (T q) = q := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  have hCoord : inner ℝ (p : E5) RoundS4CyclicGeometry.north = (p : E5) 0 := by
    simp [RoundS4CyclicGeometry.north, EuclideanSpace.inner_single_right]
  by_cases hp : 0 ≤ (p : E5) 0
  · refine ⟨false, ambientChart RoundS4CyclicGeometry.tailNegEquiv.symm,
      ?_, ?_⟩
    · rw [← hCharts.1]
      exact Function.LeftInverse.injective RoundS4CyclicGeometry.chartZero_inverse
    · intro q hq
      have hne : (q : E5) ≠ -RoundS4CyclicGeometry.north := by
        intro heq
        have hInner : inner ℝ (p : E5) (q : E5) ≤ 0 := by
          rw [heq, inner_neg_right, hCoord]
          exact neg_nonpos.mpr hp
        exact (not_le_of_gt (hq.trans hρ))
          (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hInner)
      refine ⟨ambientChart_differentiable RoundS4CyclicGeometry.neg_north_norm _ q hne, ?_⟩
      rw [← hCharts.1]
      exact RoundS4CyclicGeometry.chartZero_leftInverse q hne
  · refine ⟨true, ambientChart RoundS4CyclicGeometry.reflectedTailPosEquiv.symm,
      ?_, ?_⟩
    · rw [← hCharts.2.1]
      exact Function.LeftInverse.injective RoundS4CyclicGeometry.chartInfinity_inverse
    · intro q hq
      have hne : (q : E5) ≠ RoundS4CyclicGeometry.north := by
        intro heq
        have hInner : inner ℝ (p : E5) (q : E5) ≤ 0 := by
          rw [heq, hCoord]
          exact le_of_lt (lt_of_not_ge hp)
        exact (not_le_of_gt (hq.trans hρ))
          (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hInner)
      refine ⟨ambientChart_differentiable RoundS4CyclicGeometry.north_norm _ q hne, ?_⟩
      rw [← hCharts.2.1]
      exact RoundS4CyclicGeometry.chartInfinity_leftInverse q hne

run_cmd recordBoundary "SAME_STEREOGRAPHIC_CHART_CONTAINS_CAP"

private theorem ambient_metric (c : Bool) (q u v : E4) :
    inner ℝ (ambientDerivative c q u) (ambientDerivative c q v) =
      conformalFactor q ^ 2 * inner ℝ u v := by
  have h := (native_metric c q u v).2.2
  unfold roundInner at h
  rw [(native_metric c q u v).1, (native_metric c q v u).1] at h
  change inner ℝ (ambientDerivative c q u) (ambientDerivative c q v) = _ at h
  exact h

private abbrev coordinateBasis : OrthonormalBasis (Fin 4) ℝ E4 :=
  EuclideanSpace.basisFun (Fin 4) ℝ

private theorem gram_determinant (L : E4 →L[ℝ] E4) (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (Matrix.det (fun i j : Fin 4 =>
      a ^ 2 * inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j)))) =
      a ^ 4 * |L.det| := by
  let M := LinearMap.toMatrix coordinateBasis.toBasis coordinateBasis.toBasis L.toLinearMap
  have hM (i j : Fin 4) : M i j = L (coordinateBasis j) i := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr (ι := Fin 4) (𝕜 := ℝ) (L (coordinateBasis j)) i
  have hGram : (fun i j : Fin 4 => a ^ 2 * inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j))) =
      (a ^ 2) • (Mᵀ * M) := by
    ext i j
    change a ^ 2 * inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j)) =
      a ^ 2 * (Mᵀ * M) i j
    rw [PiLp.inner_apply, Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.transpose_apply, hM, RCLike.inner_apply, conj_trivial]
    ring
  have hDet : M.det = L.det := LinearMap.det_toMatrix coordinateBasis.toBasis L.toLinearMap
  rw [hGram, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, hDet]
  rw [show (a ^ 2) ^ 4 * (L.det * L.det) = (a ^ 4 * |L.det|) ^ 2 by
    rw [mul_pow, sq_abs]
    ring]
  exact Real.sqrt_sq (mul_nonneg (pow_nonneg ha 4) (abs_nonneg _))

private theorem conformal_normal_jacobian (p : S4)
    (expP : (ℝ ∙ (p : E5))ᗮ → S4) (e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)
    (c : Bool) (F : E4 → E4) (x : E4)
    (hExpSmooth : ContDiff ℝ ∞ (fun v => (expP v : E5)))
    (hFD : HasFDerivAt F (fderiv ℝ F x) x)
    (hSame : (fun u : E4 => (expP (e u) : E5)) =ᶠ[𝓝 x] (fun u => sigma c (F u)))
    (hGram : ∀ b : OrthonormalBasis (Fin 4) ℝ (ℝ ∙ (p : E5))ᗮ,
      let D := fderiv ℝ (fun v => (expP v : E5)) (e x)
      Real.sqrt (Matrix.det (fun i j : Fin 4 => inner ℝ (D (b i)) (D (b j)))) =
        Real.sinc ‖e x‖ ^ 3) :
    conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = Real.sinc ‖x‖ ^ 3 := by
  let V := (ℝ ∙ (p : E5))ᗮ
  let eL : E4 →L[ℝ] V := e.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fderiv ℝ F x
  let D := fderiv ℝ (fun v : V => (expP v : E5)) (e x)
  have hNormalDeriv : HasFDerivAt (fun u : E4 => (expP (e u) : E5)) (D.comp eL) x :=
    ((hExpSmooth.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
      eL.hasFDerivAt
  have hChartDeriv : HasFDerivAt (fun u : E4 => sigma c (F u))
      ((ambientDerivative c (F x)).comp L) x :=
    ((ambient_derivative c (F x)).1).comp x (hFD)
  have hLinear : D.comp eL = (ambientDerivative c (F x)).comp L :=
    hNormalDeriv.fderiv.symm.trans (hSame.fderiv_eq.trans hChartDeriv.fderiv)
  let b := coordinateBasis.map e
  have hEntry (i : Fin 4) : D (b i) = ambientDerivative c (F x) (L (coordinateBasis i)) := by
    rw [OrthonormalBasis.map_apply]
    exact congrArg (fun R : E4 →L[ℝ] E5 => R (coordinateBasis i)) hLinear
  have hMatrix :
      (fun i j : Fin 4 => inner ℝ (D (b i)) (D (b j))) =
        (fun i j : Fin 4 => conformalFactor (F x) ^ 2 *
          inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j))) := by
    funext i j
    rw [hEntry i, hEntry j]
    exact ambient_metric c (F x) (L (coordinateBasis i)) (L (coordinateBasis j))
  have hSqrt : Real.sqrt (Matrix.det (fun i j : Fin 4 => inner ℝ (D (b i)) (D (b j)))) =
      Real.sinc ‖e x‖ ^ 3 := (hGram b)
  rw [hMatrix, gram_determinant L (conformalFactor (F x)) (conformalFactor_positive _).le,
    e.norm_map] at hSqrt
  exact hSqrt

run_cmd recordBoundary "CONFORMAL_COORDINATE_GRAM_AND_DETERMINANT"

private theorem change_round_measure (c : Bool) (N : E4 → S4) (F : E4 → E4)
    (J : E4 → ℝ) (B : Set E4) (C : Set S4)
    (hN : Measurable N) (hJ : Measurable J) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hCoord : ∀ x ∈ B, sphereMap c (F x) = N x)
    (hImage : (sphereMap c) ⁻¹' C = F '' B) (hFInj : InjOn F B)
    (hFD : ∀ x ∈ B, HasFDerivAt F (fderiv ℝ F x) x)
    (hJac : ∀ x ∈ B, conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = J x) :
    Measure.map N (((volume : Measure E4).restrict B).withDensity
      (fun x => ENNReal.ofReal (J x))) = S4RoundVolume.roundVolume.restrict C ∧
    ∀ f : S4 → ℝ, Measurable f →
      (∫ q in C, f q ∂S4RoundVolume.roundVolume) = ∫ x in B, J x * f (N x) := by
  let w : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (conformalFactor x ^ 4)
  let j : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (J x)
  let η := ((volume : Measure E4).restrict B).withDensity j
  let μ := S4RoundVolume.roundVolume
  have hσ : Measurable (sphereMap c) := (sphereMap_smooth c 0).continuous.measurable
  have hw : Measurable w := by
    change Measurable S4RoundVolume.density
    exact S4RoundVolume.density_measurable
  have hj : Measurable j := hJ.ennreal_ofReal
  have hImageMeas : MeasurableSet (F '' B) := hImage ▸ hσ hC
  have hRestrict : μ.restrict C =
      Measure.map (sphereMap c) (((volume : Measure E4).restrict (F '' B)).withDensity w) := by
    have hμ : μ = Measure.map (sphereMap c) ((volume : Measure E4).withDensity w) :=
      (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
    rw [hμ, Measure.restrict_map hσ hC, hImage, restrict_withDensity hImageMeas w]
  have hLin (g : S4 → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ y, g y ∂μ.restrict C) = ∫⁻ x, g x ∂Measure.map N η := by
    have hRight : (∫⁻ x, g x ∂Measure.map N η) =
        ∫⁻ x in B, j x * g (N x) := by
      rw [lintegral_map hg hN]
      exact lintegral_withDensity_eq_lintegral_mul _ hj (hg.comp hN)
    rw [hRestrict, lintegral_map hg hσ, hRight]
    have hg' : Measurable (fun u : E4 => g (sphereMap c u)) := hg.comp hσ
    rw [lintegral_withDensity_eq_lintegral_mul ((volume : Measure E4).restrict (F '' B)) hw hg']
    change (∫⁻ u in F '' B, w u * g (sphereMap c u)) = ∫⁻ x in B, j x * g (N x)
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E4) hB
      (fun x hx => (hFD x hx).hasFDerivWithinAt) hFInj
      (fun u => w u * g (sphereMap c u))]
    apply setLIntegral_congr_fun hB
    intro x hx
    change ENNReal.ofReal |(fderiv ℝ F x).det| * (w (F x) * g (sphereMap c (F x))) =
      j x * g (N x)
    rw [hCoord x hx, ← mul_assoc]
    congr 1
    change ENNReal.ofReal |(fderiv ℝ F x).det| * ENNReal.ofReal (conformalFactor (F x) ^ 4) =
      ENNReal.ofReal (J x)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hJac x hx]
  have hMap : Measure.map N η = μ.restrict C := by
    apply Measure.ext
    intro s hs
    let g : S4 → ℝ≥0∞ := s.indicator 1
    have hg : Measurable g := measurable_const.indicator hs
    calc
      _ = ∫⁻ q, g q ∂Measure.map N η := (lintegral_indicator_one hs).symm
      _ = ∫⁻ q, g q ∂μ.restrict C := (hLin g hg).symm
      _ = _ := lintegral_indicator_one hs
  refine ⟨hMap, ?_⟩
  intro f hf
  change (∫ q, f q ∂μ.restrict C) = ∫ x in B, J x * f (N x)
  rw [← hMap, integral_map hN.aemeasurable hf.aestronglyMeasurable]
  have hFinite : ∀ᵐ x ∂((volume : Measure E4).restrict B), j x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change (∫ x, f (N x) ∂η) = _
  rw [integral_withDensity_eq_integral_toReal_smul hj hFinite]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB] with x hx
  have hJNonneg : 0 ≤ J x := hJac x hx ▸
    mul_nonneg (pow_nonneg (conformalFactor_positive _).le 4) (abs_nonneg _)
  change (ENNReal.ofReal (J x)).toReal * f (N x) = J x * f (N x)
  rw [ENNReal.toReal_ofReal hJNonneg]

run_cmd recordBoundary "SAME_B212_NATIVE_RESTRICTED_MEASURE_CHANGE"

set_option linter.unusedTactic false in
theorem original_normal_exponential_transports_literal_round_measure_with_radial_jacobian :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    let d := fun (p q : S4) => InnerProductGeometry.angle (p : E5) (q : E5)
    ∀ p : S4,
    let V := (ℝ ∙ (p : E5))ᗮ
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
    let B := Metric.ball (0 : E4) ρ
    let C := {q : S4 | d p q < ρ}
    let J := fun (x : E4) => Real.sinc ‖x‖ ^ 3
    ∃ N : E4 → S4,
      (∀ x : E4, (N x : E5) =
        Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) ∧
      Measurable N ∧ N 0 = p ∧ IsOpen C ∧
      Set.InjOn N B ∧ N '' B = C ∧
      (∀ x ∈ B, d p (N x) = ‖x‖) ∧
      Measure.map N (((volume : Measure E4).restrict B).withDensity
        (fun x => ENNReal.ofReal (J x))) = μ.restrict C ∧
      ∀ f : S4 → ℝ, Measurable f →
        (∫ q in C, f q ∂μ) = ∫ x in B, J x * f (N x) := by
  intro μ d p V e ρ hρ hHalf B C J
  have hρπ : ρ < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  have hB : IsOpen B := Metric.isOpen_ball
  have hBall (x : E4) : x ∈ B ↔ ‖x‖ < ρ := by
    change dist x (0 : E4) < ρ ↔ _
    rw [dist_zero_right]
  obtain ⟨_, expP, logP, hExp, hZero, hLog, hExpLog, hExpSmooth, hSincSmooth,
    _, _, _, _, hGram⟩ :=
    S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
  let eL : E4 →L[ℝ] V := e.toContinuousLinearEquiv.toContinuousLinearMap
  let N : E4 → S4 := fun x => expP (e x)
  have hNAmb : ContDiff ℝ ∞ (fun x => (N x : E5)) := hExpSmooth.comp eL.contDiff
  have hNCont : Continuous N :=
    hNAmb.continuous.subtype_mk (fun x => (N x).property)
  have hNMeasure : Measurable N := hNCont.measurable
  have hJMeasure : Measurable J := by
    have hJContinuous : Continuous (fun x : E4 => Real.sinc ‖e x‖ ^ 3) :=
      (hSincSmooth.comp eL.contDiff).continuous.pow 3
    have hJValue : (fun x : E4 => Real.sinc ‖e x‖ ^ 3) = J := by
      funext x
      change Real.sinc ‖e x‖ ^ 3 = Real.sinc ‖x‖ ^ 3
      rw [e.norm_map]
    exact (hJValue ▸ hJContinuous).measurable
  have hExplicit (x : E4) : (N x : E5) =
      Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5) := by
    simpa only [e.norm_map] using hExp (e x)
  have hNZero : N 0 = p := by
    change expP (e 0) = p
    rw [map_zero, hZero]
  have hOpenCap : IsOpen C :=
    isOpen_lt (sphere_angle_continuous p) continuous_const
  have hExpRange (x : E4) (hx : x ∈ B) : ‖e x‖ < Real.pi := by
    rw [e.norm_map]
    exact ((hBall x).mp hx).trans hρπ
  have hAngleN (x : E4) (hx : x ∈ B) : d p (N x) = ‖x‖ :=
    ((hExpLog (e x) (hExpRange x hx)).1).trans (e.norm_map x)
  have hNInj : InjOn N B := by
    intro x hx y hy hxy
    apply e.injective
    calc
      e x = logP (N x) := ((hExpLog (e x) (hExpRange x hx)).2).symm
      _ = logP (N y) := congrArg logP hxy
      _ = e y := (hExpLog (e y) (hExpRange y hy)).2
  have hNC (x : E4) (hx : x ∈ B) : N x ∈ C := by
    change d p (N x) < ρ
    rw [hAngleN x hx]
    exact (hBall x).mp hx
  have hNImage : N '' B = C := by
    apply subset_antisymm
    · rintro q ⟨x, hx, rfl⟩
      exact hNC x hx
    · intro q hq
      have hq' : d p q < ρ := hq
      obtain ⟨_, hLogNorm, hLogExp⟩ := hLog q (hq'.trans hρπ)
      refine ⟨e.symm (logP q), (hBall _).mpr ?_, ?_⟩
      · rw [e.symm.norm_map, hLogNorm]
        exact hq'
      · change expP (e (e.symm (logP q))) = q
        rw [e.apply_symm_apply, hLogExp]
  run_tac do liftM (recordBoundary "SAME_B635_EXPONENTIAL_AND_EXACT_BALL_CAP")
  obtain ⟨c, T, hσInj, hT⟩ := chosen_stereographic_branch p ρ hHalf
  let F : E4 → E4 := fun x => T (N x)
  have hCoord (x : E4) (hx : x ∈ B) : sphereMap c (F x) = N x :=
    (hT (N x) (hNC x hx)).2
  have hFInj : InjOn F B := by
    intro x hx y hy hxy
    apply hNInj hx hy
    exact (hCoord x hx).symm.trans ((congrArg (sphereMap c) hxy).trans (hCoord y hy))
  have hFImage : (sphereMap c) ⁻¹' C = F '' B := by
    ext y
    constructor
    · intro hy
      have hy' : sphereMap c y ∈ N '' B := hNImage.symm ▸ hy
      obtain ⟨x, hx, hxy⟩ := hy'
      exact ⟨x, hx, hσInj ((hCoord x hx).trans hxy)⟩
    · rintro ⟨x, hx, rfl⟩
      change sphereMap c (F x) ∈ C
      rw [hCoord x hx]
      exact hNC x hx
  have hFD (x : E4) (hx : x ∈ B) : HasFDerivAt F (fderiv ℝ F x) x := by
    exact ((hT (N x) (hNC x hx)).1.comp x
      (hNAmb.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hJac (x : E4) (hx : x ∈ B) :
      conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = J x := by
    have hGerm : (fun u : E4 => (N u : E5)) =ᶠ[𝓝 x] (fun u => sigma c (F u)) := by
      filter_upwards [hB.mem_nhds hx] with y hy
      exact (congrArg (fun z : S4 => (z : E5)) (hCoord y hy)).symm
    exact conformal_normal_jacobian p expP e c F x hExpSmooth (hFD x hx) hGerm
      (fun b => (hGram (e x) b (hExpRange x hx)).2.2)
  run_tac do liftM (recordBoundary "SAME_EXPD_AND_POSITIVE_JACOBIAN")
  have hTransport :=
    change_round_measure c N F J B C hNMeasure hJMeasure hB.measurableSet hOpenCap.measurableSet
      hCoord hFImage hFInj hFD hJac
  exact ⟨N, hExplicit, hNMeasure, hNZero, hOpenCap, hNInj, hNImage, hAngleN, hTransport⟩

run_cmd recordBoundary "SAME_NATIVE_NORMAL_MEASURE_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeNormalCoordinateRoundMeasure
