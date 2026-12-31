import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConePolar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Actual integer angle-cover map and Euclidean extension of its metric pullback

The base map has unchanged radius and degree n in angle. It is smooth off the
axis. Its pulled-back cone metric is proved to be the original Euclidean pairing;
that pairing extends smoothly across the covering origin. Smoothness of the base
map itself at the origin is not asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace ContDiff
open Filter Topology

namespace KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotBoundaryTorus

/-- Globally defined radius-preserving integer angle map on the actual E2. -/
def coverMap (n : ℕ) (z : E2) : E2 :=
  ‖z‖ • Complex.orthonormalBasisOneI.repr ((normalComplexCLM (radialUnit z)) ^ n)

theorem normalComplexCLM_circle (c : Circle) : normalComplexCLM (circlePoint c) = c := by
  change Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr (c : ℂ)) = _
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply _

theorem coverMap_polarPoint (n : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    coverMap n (polarPoint p) = coveredPolar (n : ℝ) p := by
  rw [coverMap, polarPoint_norm, abs_of_pos hp, radialUnit_polarPoint hp,
    normalComplexCLM_circle]
  change p.1 • Complex.orthonormalBasisOneI.repr ((Circle.exp p.2 : ℂ) ^ n) =
    p.1 • Complex.orthonormalBasisOneI.repr (Circle.exp ((n : ℝ) * p.2) : ℂ)
  congr 2
  simp only [Circle.coe_exp, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

theorem coverMap_contDiffAt (n : ℕ) {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (coverMap n) z := by
  have hc := normalComplexCLM.contDiff.contDiffAt.comp z (radialUnit_contDiffAt hz)
  exact (contDiffAt_norm ℝ hz).smul
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp z (hc.pow n))

theorem coverMap_norm (n : ℕ) (z : E2) : ‖coverMap n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, coverMap]
  · rw [coverMap, norm_smul, Complex.orthonormalBasisOneI.repr.norm_map, norm_pow]
    have h : ‖normalComplexCLM (radialUnit z)‖ = 1 := by
      change ‖Complex.orthonormalBasisOneI.repr.symm (radialUnit z)‖ = 1
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, radialUnit_norm hz]
    simp [h]

theorem coverMap_ne_zero (n : ℕ) {z : E2} (hz : z ≠ 0) : coverMap n z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [coverMap_norm]
  exact norm_ne_zero_iff.mpr hz

/-- Every actual normal point has literal polar representatives, including the cut ray. -/
theorem polarPoint_norm_arg (z : E2) :
    polarPoint (‖z‖, (normalComplexCLM z).arg) = z := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (polarPoint (‖z‖, (normalComplexCLM z).arg)) = normalComplexCLM z
  rw [polarPoint, map_smul, normalComplexCLM_circle]
  have hn : ‖normalComplexCLM z‖ = ‖z‖ :=
    Complex.orthonormalBasisOneI.repr.symm.norm_map z
  simpa [Circle.coe_exp, Complex.real_smul, hn] using
    Complex.norm_mul_exp_arg_mul_I (normalComplexCLM z)

/-- The actual polar differential is surjective at every positive radius. -/
theorem polarDerivative_surjective {p : ℝ × ℝ} (hp : 0 < p.1) :
    Function.Surjective (polarDerivative p) := by
  intro u
  refine ⟨(radialForm (polarPoint p) u, p.1⁻¹ * angularForm (polarPoint p) u), ?_⟩
  rw [polarDerivative_apply, ← angularUnit_polarPoint hp, ← radialUnit_polarPoint hp]
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), one_mul]
  exact frame_expansion (polarPoint_ne_zero hp) u

/-- The chain rule for the genuine global cover, identified from actual polar germs. -/
theorem coverMap_fderiv_polar (n : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) (u : ℝ × ℝ) :
    fderiv ℝ (coverMap n) (polarPoint p) (polarDerivative p u) =
      fderiv ℝ (coveredPolar (n : ℝ)) p u := by
  have hd := ((coverMap_contDiffAt n (polarPoint_ne_zero hp)).differentiableAt (by simp)).hasFDerivAt
  have he : (fun q => coverMap n (polarPoint q)) =ᶠ[𝓝 p] coveredPolar (n : ℝ) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact coverMap_polarPoint n hq
  have hcomp := hd.comp p (polarPoint_hasFDerivAt p)
  have heq := hcomp.congr_of_eventuallyEq he.symm
  rw [heq.fderiv]
  rfl

/-- The complete actual metric pullback is Euclidean on all punctured normal tangents. -/
theorem coverMap_metric_pullback {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0) (u v : E2) :
    metric (n : ℝ) (coverMap n z) (fderiv ℝ (coverMap n) z u)
      (fderiv ℝ (coverMap n) z v) = ⟪u, v⟫_ℝ := by
  let p : ℝ × ℝ := (‖z‖, (normalComplexCLM z).arg)
  have hp : 0 < p.1 := norm_pos_iff.mpr hz
  have hpz : polarPoint p = z := polarPoint_norm_arg z
  obtain ⟨a, ha⟩ := polarDerivative_surjective hp u
  obtain ⟨b, hb⟩ := polarDerivative_surjective hp v
  rw [← hpz, ← ha, ← hb, coverMap_polarPoint n hp,
    coverMap_fderiv_polar n hp, coverMap_fderiv_polar n hp]
  simpa only [polarPoint_fderiv] using
    metric_angle_cover_eq_euclidean (by exact_mod_cast hn : (n : ℝ) ≠ 0) hp a b

/-- Actual map surjectivity, with the angle divided by the fixed integer. -/
theorem coverMap_surjective {n : ℕ} (hn : n ≠ 0) : Function.Surjective (coverMap n) := by
  intro z
  by_cases hz : z = 0
  · refine ⟨0, ?_⟩
    simp [coverMap, hz]
  · let p : ℝ × ℝ := (‖z‖, (normalComplexCLM z).arg / (n : ℝ))
    have hp : 0 < p.1 := norm_pos_iff.mpr hz
    refine ⟨polarPoint p, ?_⟩
    rw [coverMap_polarPoint n hp]
    have he : angleCover (n : ℝ) p = (‖z‖, (normalComplexCLM z).arg) := by
      apply Prod.ext
      · rfl
      change (n : ℝ) * ((normalComplexCLM z).arg / (n : ℝ)) = _
      field_simp
    rw [coveredPolar, he, polarPoint_norm_arg]

/-- No nonzero tangent is collapsed by the genuine cover differential off-axis. -/
theorem coverMap_fderiv_injective {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ (coverMap n) z) := by
  intro u v huv
  have hu : fderiv ℝ (coverMap n) z (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have he := coverMap_metric_pullback hn hz (u - v) (u - v)
  rw [hu] at he
  have hzero : ⟪u - v, u - v⟫_ℝ = 0 := by simpa [metric] using he.symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Exact pullback of the angular one-form through the genuine global cover. -/
theorem coverMap_thetaForm (n : ℕ) {z : E2} (hz : z ≠ 0) (u : E2) :
    thetaForm (coverMap n z) (fderiv ℝ (coverMap n) z u) =
      (n : ℝ) * thetaForm z u := by
  let p : ℝ × ℝ := (‖z‖, (normalComplexCLM z).arg)
  have hp : 0 < p.1 := norm_pos_iff.mpr hz
  have hpz : polarPoint p = z := polarPoint_norm_arg z
  obtain ⟨a, ha⟩ := polarDerivative_surjective hp u
  rw [← hpz, ← ha, coverMap_polarPoint n hp, coverMap_fderiv_polar n hp,
    thetaForm_angle_cover hp]
  have ht : thetaForm (polarPoint p) (polarDerivative p a) = a.2 := by
    rw [thetaForm_eq (polarPoint_ne_zero hp)]
    change ‖polarPoint p‖⁻¹ * angularForm (polarPoint p) (polarDerivative p a) = _
    rw [angularForm_polarDerivative hp, polarPoint_norm, abs_of_pos hp]
    field_simp
  rw [ht]

/-- The pulled-back coefficients have the explicitly proved smooth Euclidean extension. -/
theorem coverMap_metric_smooth_extension {n : ℕ} (hn : n ≠ 0) (u v : E2) :
    ∃ g : E2 → ℝ, ContDiff ℝ ∞ g ∧
      (∀ z ≠ 0, g z = metric (n : ℝ) (coverMap n z)
        (fderiv ℝ (coverMap n) z u) (fderiv ℝ (coverMap n) z v)) ∧
      g 0 = ⟪u, v⟫_ℝ := by
  refine ⟨fun _ => ⟪u, v⟫_ℝ, contDiff_const, ?_, rfl⟩
  intro z hz
  exact (coverMap_metric_pullback hn hz u v).symm

end KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
