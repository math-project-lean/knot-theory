import KnotHolonomy.FullContracts20261013.ASDNormalConventions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The literal native normal circle from ASDNormalConventions, with its actual
positive angular velocity. Its radius, angular coefficient, and shrinking
velocity are computed before any connection is used. The original open
adapted chart supplies a radius valid for all angular parameters.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.NativeNormalMeridianCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions

/-- Derivative of the original coordinate-positive normal circle. -/
def nativeMeridianVelocity (r t : ℝ) : Model 4 :=
  (-r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 3

theorem nativeMeridianCoordinates_hasDerivAt (x : Model 2) (r t : ℝ) :
    HasDerivAt (nativeMeridianCoordinates x r) (nativeMeridianVelocity r t) t := by
  have h := ((hasDerivAt_const t (axisCoordinates x)).add
    (((Real.hasDerivAt_cos t).const_mul r).smul_const
      (EuclideanSpace.basisFun (Fin 4) ℝ 2))).add
        (((Real.hasDerivAt_sin t).const_mul r).smul_const
          (EuclideanSpace.basisFun (Fin 4) ℝ 3))
  change HasDerivAt (fun s : ℝ =>
    axisCoordinates x + (r * Real.cos s) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
      (r * Real.sin s) • EuclideanSpace.basisFun (Fin 4) ℝ 3) _ t
  convert h using 1 <;>
    simp only [nativeMeridianVelocity,Pi.add_apply,zero_add,mul_neg,neg_mul]

theorem nativeMeridianCoordinates_contDiff (x : Model 2) (r : ℝ) :
    ContDiff ℝ ∞ (nativeMeridianCoordinates x r) := by
  exact (contDiff_const.add
    ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const)).add
      ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)

private theorem scaled_trigonometric_squares (r t : ℝ) :
    (r * Real.cos t)^2 + (r * Real.sin t)^2 = r^2 := by
  calc
    _ = r^2 * ((Real.sin t)^2 + (Real.cos t)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

/-- The normal connection term sees zero tangential velocity. The positive
angular coefficient is one, while both displacement and velocity have norm r.
These are literal equalities, including all radius factors. -/
theorem nativeMeridianCoordinates_geometry (x : Model 2) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    normalRadius (nativeMeridianCoordinates x r t) = r ∧
    baseCoordinates (nativeMeridianVelocity r t) = 0 ∧
    ¬ ((nativeMeridianCoordinates x r t) 2 = 0 ∧
      (nativeMeridianCoordinates x r t) 3 = 0) ∧
    angularCoefficient (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t) = 1 ∧
    ‖nativeMeridianCoordinates x r t - axisCoordinates x‖ = r ∧
    ‖nativeMeridianVelocity r t‖ = r := by
  have hsq : ((nativeMeridianCoordinates x r t) 2)^2 +
      ((nativeMeridianCoordinates x r t) 3)^2 = r^2 := by
    simpa [nativeMeridianCoordinates,axisCoordinates,EuclideanSpace.basisFun_apply]
      using scaled_trigonometric_squares r t
  have hnum : (nativeMeridianCoordinates x r t) 2 * (nativeMeridianVelocity r t) 3 -
      (nativeMeridianCoordinates x r t) 3 * (nativeMeridianVelocity r t) 2 = r^2 := by
    simp only [nativeMeridianCoordinates,axisCoordinates,nativeMeridianVelocity,
      PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.basisFun_apply]
    norm_num
    nlinarith [scaled_trigonometric_squares r t]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [normalRadius,hsq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  · simp [baseCoordinates,nativeMeridianVelocity,EuclideanSpace.basisFun_apply]
  · rintro ⟨h2,h3⟩
    rw [h2,h3] at hsq
    nlinarith
  · rw [angularCoefficient,hnum,hsq,div_self (pow_ne_zero 2 hr.ne')]
  · have hn : ‖nativeMeridianCoordinates x r t - axisCoordinates x‖^2 = r^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [nativeMeridianCoordinates,axisCoordinates,EuclideanSpace.basisFun_apply,
        Fin.sum_univ_four] using scaled_trigonometric_squares r t
    nlinarith [norm_nonneg (nativeMeridianCoordinates x r t - axisCoordinates x)]
  · have hn : ‖nativeMeridianVelocity r t‖^2 = r^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [nativeMeridianVelocity,EuclideanSpace.basisFun_apply,Fin.sum_univ_four,
        neg_mul,neg_sq,add_comm] using scaled_trigonometric_squares r t
    nlinarith [norm_nonneg (nativeMeridianVelocity r t)]

/-- An original adapted chart contains the whole small circle, uniformly in
the angular parameter. No circle-domain premise remains for the actual caller. -/
theorem exists_nativeMeridian_chart_radius {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (C : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp C.chart.open_source (axisCoordinates x) hx
  refine ⟨R,hR,fun r hr hrR t => hball ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,(nativeMeridianCoordinates_geometry x hr t).2.2.2.2.1]
  exact hrR

#print axioms nativeMeridianCoordinates_hasDerivAt
#print axioms nativeMeridianCoordinates_contDiff
#print axioms nativeMeridianCoordinates_geometry
#print axioms exists_nativeMeridian_chart_radius
end KnotHolonomy.ContractRevision20261031.NativeNormalMeridianCoordinates
end
