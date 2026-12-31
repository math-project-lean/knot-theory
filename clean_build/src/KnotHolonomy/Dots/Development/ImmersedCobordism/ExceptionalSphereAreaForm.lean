import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereSouthAreaDerivative
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Topology.Instances.Matrix

/-! # Globally defined normalized area covectors on the actual exceptional sphere

The definition contracts the actual ambient determinant with the outward unit
normal and pulls back through the genuine differential of the sphere inclusion.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupAmbientVolume : BlowupE3 [⋀^Fin 3]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det with
    cont := by
      change Continuous (fun v : Fin 3 → BlowupE3 => Matrix.det (fun i j => (v j) i))
      apply Continuous.matrix_det
      fun_prop }

theorem blowupAmbientVolume_apply (v : Fin 3 → BlowupE3) :
    blowupAmbientVolume v = Matrix.det (fun i j => (v j) i) := rfl

theorem blowupSphere_inclusion_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, BlowupE3) ∞ (fun s : BlowupSphere => s.val) := by
  intro s
  rcases blowupSphereCharts_cover s with hn | hs
  · have hc := (contMDiffOn_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas).contMDiffAt
      (northSphereChart.open_source.mem_nhds hn)
    apply (northSphereVector_smooth.contMDiff.contMDiffAt.comp s hc).congr_of_eventuallyEq
    filter_upwards [northSphereChart.open_source.mem_nhds hn] with t ht
    exact congrArg Subtype.val (northSphere_northSlope t ht).symm
  · have hc := (contMDiffOn_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas).contMDiffAt
      (southSphereChart.open_source.mem_nhds hs)
    have hv := sphereFlipVector_smooth.comp northSphereVector_smooth
    apply (hv.contMDiff.contMDiffAt.comp s hc).congr_of_eventuallyEq
    filter_upwards [southSphereChart.open_source.mem_nhds hs] with t ht
    exact congrArg Subtype.val (southSphere_southSlope t ht).symm

/-- The actual sphere-chart derivative, with the canonical tangent adapter explicit. -/
def sphereChartTangent (φ : ℂ → BlowupSphere) (z : ℂ) :
    ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z) :=
  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

theorem sphere_inclusion_chart_derivative (φ : ℂ → BlowupSphere) (z h : ℂ)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) :
    mvfderiv 𝓘(ℝ, ℂ) (fun s : BlowupSphere => s.val) (φ z) (sphereChartTangent φ z h) =
      fderiv ℝ (fun w => (φ w).val) z h := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  have hc := congrArg (fun L => L (e.symm h))
    (mvfderiv_comp z ((blowupSphere_inclusion_smooth (φ z)).mdifferentiableAt (by simp)) hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (fun w => (φ w).val) z) (e.toContinuousLinearMap (e.symm h)) =
    (mvfderiv 𝓘(ℝ, ℂ) (fun s : BlowupSphere => s.val) (φ z))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) (e.symm h)) at hc
  rw [hid] at hc
  exact hc.symm

/-- Genuine global alternating two-covectors, on the retained tangent spaces. -/
def exceptionalSphereAreaForm (s : BlowupSphere) :
    (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / (4 * Real.pi)) • (blowupAmbientVolume.curryLeft s.val).compContinuousLinearMap
    (mvfderiv 𝓘(ℝ, ℂ) (fun t : BlowupSphere => t.val) s)

theorem exceptionalSphereAreaForm_apply (s : BlowupSphere)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) s) :
    exceptionalSphereAreaForm s v =
      Matrix.det (fun i j : Fin 3 =>
        (Matrix.vecCons s.val (fun k => mvfderiv 𝓘(ℝ, ℂ) (fun t : BlowupSphere => t.val) s (v k)) j) i) /
        (4 * Real.pi) := by
  simp only [exceptionalSphereAreaForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  change (1 / (4 * Real.pi)) * Matrix.det (fun i j : Fin 3 =>
    (Matrix.vecCons s.val (fun k => mvfderiv 𝓘(ℝ, ℂ) (fun t : BlowupSphere => t.val) s (v k)) j) i) = _
  ring

/-- Chart pullback of the actual global covectors, not an independently assigned coefficient. -/
def exceptionalSphereAreaChart (φ : ℂ → BlowupSphere) (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  (exceptionalSphereAreaForm (φ z)).compContinuousLinearMap (sphereChartTangent φ z)

theorem exceptionalSphereAreaChart_north_apply (z : ℂ) (v : Fin 2 → ℂ) :
    exceptionalSphereAreaChart northSphere z v =
      ((v 0).re * (v 1).im - (v 0).im * (v 1).re) / (Real.pi * (1 + Complex.normSq z)^2) := by
  rw [exceptionalSphereAreaChart, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    exceptionalSphereAreaForm_apply]
  simp only [Function.comp_apply, sphere_inclusion_chart_derivative northSphere z _
    ((northSphere_smooth z).mdifferentiableAt (by simp))]
  change Matrix.det (fun i j : Fin 3 =>
    (![(northSphere z).val, fderiv ℝ (fun w : ℂ => (northSphere w).val) z (v 0),
      fderiv ℝ (fun w : ℂ => (northSphere w).val) z (v 1)] j) i) / (4 * Real.pi) = _
  rw [northSphere_outward_area_det]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']

theorem exceptionalSphereAreaChart_south_apply (z : ℂ) (v : Fin 2 → ℂ) :
    exceptionalSphereAreaChart southSphere z v =
      ((v 0).re * (v 1).im - (v 0).im * (v 1).re) / (Real.pi * (1 + Complex.normSq z)^2) := by
  rw [exceptionalSphereAreaChart, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    exceptionalSphereAreaForm_apply]
  simp only [Function.comp_apply, sphere_inclusion_chart_derivative southSphere z _
    ((southSphere_smooth z).mdifferentiableAt (by simp))]
  change Matrix.det (fun i j : Fin 3 =>
    (![(southSphere z).val, fderiv ℝ (fun w : ℂ => (southSphere w).val) z (v 0),
      fderiv ℝ (fun w : ℂ => (southSphere w).val) z (v 1)] j) i) / (4 * Real.pi) = _
  rw [southSphere_outward_area_det]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']


def exceptionalComplexArea : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  { Complex.orthonormalBasisOneI.toBasis.det with
    cont := by
      change Continuous (fun v : Fin 2 → ℂ => Matrix.det (fun i j => (![ (v j).re, (v j).im ] i)))
      apply Continuous.matrix_det
      fun_prop }

theorem exceptionalComplexArea_apply (v : Fin 2 → ℂ) :
    exceptionalComplexArea v = (v 0).re * (v 1).im - (v 0).im * (v 1).re := by
  change Matrix.det (fun i j : Fin 2 => (![ (v j).re, (v j).im ] i)) = _
  simp [Matrix.det_fin_two]
  ring

theorem exceptionalSphereAreaChart_north (z : ℂ) :
    exceptionalSphereAreaChart northSphere z =
      (1 / (Real.pi * (1 + Complex.normSq z)^2)) • exceptionalComplexArea := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [exceptionalSphereAreaChart_north_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, exceptionalComplexArea_apply]
  simp only [div_eq_mul_inv, one_mul]
  ring

theorem exceptionalSphereAreaChart_south (z : ℂ) :
    exceptionalSphereAreaChart southSphere z =
      (1 / (Real.pi * (1 + Complex.normSq z)^2)) • exceptionalComplexArea := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [exceptionalSphereAreaChart_south_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, exceptionalComplexArea_apply]
  simp only [div_eq_mul_inv, one_mul]
  ring

theorem exceptionalSphereAreaChart_north_smooth :
    ContDiff ℝ ∞ (exceptionalSphereAreaChart northSphere) := by
  have he : exceptionalSphereAreaChart northSphere =
      fun z : ℂ => (1 / (Real.pi * (1 + Complex.normSq z)^2)) • exceptionalComplexArea :=
    funext exceptionalSphereAreaChart_north
  rw [he]
  exact (contDiff_const.div (contDiff_const.mul ((contDiff_const.add complex_normSq_smooth).pow 2))
    (fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (sphere_chart_denominator_pos z).ne'))).smul contDiff_const

theorem exceptionalSphereAreaChart_south_smooth :
    ContDiff ℝ ∞ (exceptionalSphereAreaChart southSphere) := by
  have he : exceptionalSphereAreaChart southSphere = exceptionalSphereAreaChart northSphere := by
    funext z
    rw [exceptionalSphereAreaChart_north, exceptionalSphereAreaChart_south]
  rw [he]
  exact exceptionalSphereAreaChart_north_smooth



theorem exceptionalSphereAreaChart_north_positive (z : ℂ) :
    0 < exceptionalSphereAreaChart northSphere z ![1, Complex.I] := by
  rw [exceptionalSphereAreaChart_north_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero]
  exact one_div_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos (sphere_chart_denominator_pos z)))

theorem exceptionalSphereAreaChart_south_positive (z : ℂ) :
    0 < exceptionalSphereAreaChart southSphere z ![1, Complex.I] := by
  rw [exceptionalSphereAreaChart_south_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero]
  exact one_div_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos (sphere_chart_denominator_pos z)))

/-- The global area covector is nonzero at every actual sphere point. -/
theorem exceptionalSphereAreaForm_ne_zero (s : BlowupSphere) :
    exceptionalSphereAreaForm s ≠ 0 := by
  intro hz
  rcases blowupSphereCharts_cover s with hn | hs
  · have hp := exceptionalSphereAreaChart_north_positive (northSlope s)
    unfold exceptionalSphereAreaChart at hp
    rw [northSphere_northSlope s hn, hz] at hp
    simp at hp
  · have hp := exceptionalSphereAreaChart_south_positive (southSlope s)
    unfold exceptionalSphereAreaChart at hp
    rw [southSphere_southSlope s hs, hz] at hp
    simp at hp

/-- The positive scalar curvature normalization is now identified with the
actual outward area form's north pullback. No characteristic class is asserted. -/
theorem exceptionalSphereAreaChart_north_curvature (z v w : ℂ) :
    exceptionalSphereAreaChart northSphere z ![v,w] =
      tautologicalLocalCurvatureValue z v w / (2 * Real.pi) := by
  rw [exceptionalSphereAreaChart_north_apply, tautologicalLocalCurvatureValue_formula]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']


end KnotHolonomy.Dots.Development.ImmersedCobordism
