import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set MeasureTheory KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open scoped _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod

universe u

def ExpectedNormalAngularCurl : Prop :=
  ∀ (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → ∀ z : ℂ, z ≠ 0 →
    fderiv ℝ (fun w : ℂ => chi ‖w‖ * (w.re / ‖w‖ ^ 2)) z (1 : ℂ) -
        fderiv ℝ (fun w : ℂ => chi ‖w‖ * (-w.im / ‖w‖ ^ 2)) z Complex.I =
      deriv chi ‖z‖ / ‖z‖

def ExpectedSameRawAngularCutoffDiskPeriod : Prop :=
  ∀ {K : Representative} {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega), S.GeometryConditions →
    ∀ R : ℝ, 0 < R → S.cutoff R = 0 →
      let a0 := fun w : ℂ => S.cutoff ‖w‖ * (-w.im / ‖w‖ ^ 2)
      let a1 := fun w : ℂ => S.cutoff ‖w‖ * (w.re / ‖w‖ ^ 2)
      (∫ z in Metric.closedBall (0 : ℂ) 1,
        -(R ^ 2 * (fderiv ℝ a1 ((R : ℂ) * z) (1 : ℂ) -
          fderiv ℝ a0 ((R : ℂ) * z) Complex.I)) / (2 * Real.pi)) = 1


/-- The ordered normal coordinate directions are the real axis followed by the imaginary axis. -/
theorem the_normal_angular_cutoff_has_its_literal_curl : ExpectedNormalAngularCurl := by
  intro chi hchi z hz
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hSquares (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  let L : ℂ →L[ℝ] ℝ := (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hL : (z.re • Complex.reCLM + z.re • Complex.reCLM) +
      (z.im • Complex.imCLM + z.im • Complex.imCLM) = L := by
    ext v
    simp [L, smul_eq_mul]
    ring
  have hSqNorm : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) L z := by
    simp_rw [hSquares, pow_two]
    change HasFDerivAt (Complex.re * Complex.re + Complex.im * Complex.im) L z
    rw [← hL]
    exact (hre.mul hre).add (him.mul him)
  have hSqrt (w : ℂ) : √(‖w‖ ^ 2) = ‖w‖ := Real.sqrt_sq (norm_nonneg w)
  have hNorm : HasFDerivAt (fun w : ℂ => ‖w‖) ((1 / (2 * r)) • L) z := by
    have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr.ne')).comp_hasFDerivAt z hSqNorm
    simpa only [Function.comp_def, hSqrt, r] using h

  let radial : ℝ → ℝ := fun t => chi t / t ^ 2
  let slope := (deriv chi r * r ^ 2 - chi r * (2 * r)) / (r ^ 2) ^ 2
  have hPower : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id r).fun_pow 2
  have hRatio : HasDerivAt radial slope r :=
    ((hchi.differentiable (by simp) r).hasDerivAt).div hPower (pow_ne_zero 2 hr.ne')
  have hScalar := hRatio.comp_hasFDerivAt z hNorm
  have hA1 := hScalar.mul hre
  have hA0 := hScalar.mul him.neg
  have hCoeff1 :
      (fun w : ℂ => chi ‖w‖ * (w.re / ‖w‖ ^ 2)) = fun w => radial ‖w‖ * w.re := by
    funext w
    dsimp [radial]
    ring
  have hCoeff0 :
      (fun w : ℂ => chi ‖w‖ * (-w.im / ‖w‖ ^ 2)) = fun w => radial ‖w‖ * -w.im := by
    funext w
    dsimp [radial]
    ring
  have hAtOne := congrArg (fun f : ℂ →L[ℝ] ℝ => f (1 : ℂ)) hA1.fderiv
  have hAtI := congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) hA0.fderiv
  change fderiv ℝ (fun w : ℂ => radial ‖w‖ * w.re) z (1 : ℂ) = _ at hAtOne
  change fderiv ℝ (fun w : ℂ => radial ‖w‖ * -w.im) z Complex.I = _ at hAtI
  calc
    _ = 2 * radial r + slope * (1 / (2 * r)) * (2 * (z.re ^ 2 + z.im ^ 2)) := by
      rw [hCoeff1, hCoeff0, hAtOne, hAtI]
      simp [L, r, smul_eq_mul]
      ring
    _ = deriv chi ‖z‖ / ‖z‖ := by
      rw [← hSquares z]
      change 2 * radial r + slope * (1 / (2 * r)) * (2 * r ^ 2) = deriv chi r / r
      dsimp only [radial, slope]
      field_simp [hr.ne']
      ring

set_option maxHeartbeats 1500000 in
private theorem diskPeriodFromCurl (curl : ExpectedNormalAngularCurl) :
    ExpectedSameRawAngularCutoffDiskPeriod.{u} := by
  intro K d nu omega S hGeometry R hR hAtR a0 a1
  have hAngular := hGeometry.angular
  have hchi : ContDiff ℝ ∞ S.cutoff := hAngular.2.1
  obtain ⟨epsilon, hepsilon, hPlateau⟩ := hAngular.2.2.1
  have hAtZero : S.cutoff 0 = 1 := hPlateau 0 le_rfl hepsilon.le
  let disk : Set ℂ := Metric.closedBall 0 1
  let angles : Set ℝ := Ioo (-Real.pi) Real.pi
  let rectangle : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ angles
  let density : ℂ → ℝ := fun z =>
    -(R ^ 2 * (fderiv ℝ a1 ((R : ℂ) * z) (1 : ℂ) -
      fderiv ℝ a0 ((R : ℂ) * z) Complex.I)) / (2 * Real.pi)
  let radial : ℝ → ℝ := fun t => -(R * deriv S.cutoff (R * t)) / (2 * Real.pi)
  have hTarget : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ angles :=
    Complex.polarCoord_target
  have hSubset : rectangle ⊆ Complex.polarCoord.target := by
    rw [hTarget]
    exact Set.prod_mono (fun _ h => h.1) Subset.rfl
  have hMeasurable : MeasurableSet rectangle := measurableSet_Ioc.prod measurableSet_Ioo
  have hIntegrand (p : ℝ × ℝ) (hp : p ∈ Complex.polarCoord.target) :
      p.1 • disk.indicator density (Complex.polarCoord.symm p) =
        rectangle.indicator (fun q => radial q.1) p := by
    rw [hTarget] at hp
    have hpPos : 0 < p.1 := hp.1
    have hNorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hpPos]
    have hDisk : Complex.polarCoord.symm p ∈ disk ↔ p.1 ≤ 1 := by
      change dist (Complex.polarCoord.symm p) 0 ≤ 1 ↔ p.1 ≤ 1
      rw [dist_zero_right, hNorm]
    by_cases hle : p.1 ≤ 1
    · have hRect : p ∈ rectangle := ⟨⟨hpPos, hle⟩, hp.2⟩
      have hScaledNorm : ‖(R : ℂ) * Complex.polarCoord.symm p‖ = R * p.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hNorm]
      have hNonzero : (R : ℂ) * Complex.polarCoord.symm p ≠ 0 := by
        apply norm_pos_iff.mp
        rw [hScaledNorm]
        exact mul_pos hR hpPos
      rw [Set.indicator_of_mem (hDisk.mpr hle), Set.indicator_of_mem hRect, smul_eq_mul]
      dsimp only [density, radial]
      rw [show fderiv ℝ a1 ((R : ℂ) * Complex.polarCoord.symm p) (1 : ℂ) -
          fderiv ℝ a0 ((R : ℂ) * Complex.polarCoord.symm p) Complex.I =
          deriv S.cutoff ‖(R : ℂ) * Complex.polarCoord.symm p‖ /
            ‖(R : ℂ) * Complex.polarCoord.symm p‖ from
        curl S.cutoff hchi ((R : ℂ) * Complex.polarCoord.symm p) hNonzero, hScaledNorm]
      field_simp [hR.ne', hpPos.ne', Real.pi_ne_zero]
    · have hRect : p ∉ rectangle := fun h => hle h.1.2
      rw [Set.indicator_of_notMem (fun h => hle (hDisk.mp h)),
        Set.indicator_of_notMem hRect, smul_zero]

  have hLinear (t : ℝ) : HasDerivAt (fun x : ℝ => R * x) R t := by
    simpa using (hasDerivAt_id t).const_mul R
  have hDerivative (t : ℝ) :
      HasDerivAt (fun x : ℝ => S.cutoff (R * x)) (R * deriv S.cutoff (R * t)) t := by
    rw [mul_comm R (deriv S.cutoff (R * t))]
    exact ((hchi.differentiable (by simp) (R * t)).hasDerivAt).comp t (hLinear t)
  have hContinuous : Continuous (fun t : ℝ => R * deriv S.cutoff (R * t)) :=
    continuous_const.mul ((hchi.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id))
  have hFTC : (∫ t in (0 : ℝ)..1, R * deriv S.cutoff (R * t)) = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDerivative t)
      (hContinuous.intervalIntegrable 0 1)]
    simp [hAtR, hAtZero]
  have hRadial : (∫ t in Ioc (0 : ℝ) 1, radial t) = (2 * Real.pi)⁻¹ := by
    dsimp only [radial]
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), intervalIntegral.integral_div,
      intervalIntegral.integral_neg, hFTC]
    simp
  have hAngles : (∫ _ in angles, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    change (volume (Ioo (-Real.pi) Real.pi)).toReal = 2 * Real.pi
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hRectangle : (∫ p in rectangle, radial p.1) = 1 := by
    rw [Measure.volume_eq_prod]
    have hProd := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      radial (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) angles
    simp only [mul_one] at hProd
    rw [hProd, hRadial, hAngles]
    exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  change (∫ z in disk, density z) = 1
  calc
    _ = ∫ z, disk.indicator density z := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ p in Complex.polarCoord.target, p.1 • disk.indicator density (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm (disk.indicator density)).symm
    _ = ∫ p in Complex.polarCoord.target, rectangle.indicator (fun q => radial q.1) p :=
      setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hIntegrand
    _ = ∫ p in rectangle, radial p.1 := by
      rw [integral_indicator hMeasurable, Measure.restrict_restrict_of_subset hSubset]
    _ = 1 := hRectangle

/-- The same raw angular cutoff has the negative normalized period on the scaled normal disk. -/
theorem the_same_raw_angular_cutoff_has_its_actual_unit_normal_disk_period :
    ExpectedSameRawAngularCutoffDiskPeriod.{u} :=
  diskPeriodFromCurl the_normal_angular_cutoff_has_its_literal_curl

end KnotHolonomy.ProofExecution20261113.OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod
