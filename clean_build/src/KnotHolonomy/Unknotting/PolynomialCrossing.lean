import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# An explicit single-crossing family of closed curves

The map `(h,z) ↦ (2 Re(z) Im(z), Im(z), h Re(z))` has embedded slices for
`h ≠ 0` at the level of injective smooth maps, one unordered double pair
`{1,-1}` at `h = 0`, and nonzero angular velocity on every slice.
The transverse frame below consists of actual derivatives, not independent
formal vectors.  No claim about ambient knot types or an S³ lift is made here.
-/

noncomputable section

namespace KnotHolonomy.Unknotting.PolynomialCrossing

open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-- A concrete three-dimensional real normed vector space. -/
abbrev Space := Fin 3 → ℝ

/-- A polynomial family on the complex unit circle. -/
def family (h : ℝ) (z : Circle) : Space :=
  ![2 * (z : ℂ).re * (z : ℂ).im, (z : ℂ).im, h * (z : ℂ).re]

@[simp] theorem family_apply_zero (h : ℝ) (z : Circle) :
    family h z 0 = 2 * (z : ℂ).re * (z : ℂ).im := rfl

@[simp] theorem family_apply_one (h : ℝ) (z : Circle) :
    family h z 1 = (z : ℂ).im := rfl

@[simp] theorem family_apply_two (h : ℝ) (z : Circle) :
    family h z 2 = h * (z : ℂ).re := rfl

/-- A nonzero height separates the two real coordinates of the source circle. -/
theorem family_injective {h : ℝ} (hh : h ≠ 0) : Function.Injective (family h) := by
  intro z w heq
  have him : (z : ℂ).im = (w : ℂ).im := congrFun heq 1
  have hre : h * (z : ℂ).re = h * (w : ℂ).re := congrFun heq 2
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hh hre) him)

private theorem circle_eq_one_or_neg_one_of_im_eq_zero {z : Circle}
    (him : (z : ℂ).im = 0) : z = 1 ∨ z = -1 := by
  have hnorm := Circle.normSq_coe z
  have hsquare : (z : ℂ).re ^ 2 = 1 := by
    simpa [Complex.normSq_apply, him, pow_two] using hnorm
  rcases sq_eq_one_iff.mp hsquare with hp | hn
  · left
    apply Circle.ext
    apply Complex.ext <;> simp [hp, him]
  · right
    apply Circle.ext
    apply Complex.ext <;> simp [hn, him]

/-- The middle slice has precisely one unordered double pair. -/
theorem family_zero_eq_iff (z w : Circle) :
    family 0 z = family 0 w ↔
      z = w ∨ (z = 1 ∧ w = -1) ∨ (z = -1 ∧ w = 1) := by
  constructor
  · intro heq
    have him : (z : ℂ).im = (w : ℂ).im := congrFun heq 1
    have hprod : 2 * (z : ℂ).re * (z : ℂ).im =
        2 * (w : ℂ).re * (w : ℂ).im := congrFun heq 0
    by_cases hz : (z : ℂ).im = 0
    · have hw : (w : ℂ).im = 0 := him.symm.trans hz
      rcases circle_eq_one_or_neg_one_of_im_eq_zero hz with hz' | hz' <;>
        rcases circle_eq_one_or_neg_one_of_im_eq_zero hw with hw' | hw'
      · exact Or.inl (hz'.trans hw'.symm)
      · exact Or.inr (Or.inl ⟨hz', hw'⟩)
      · exact Or.inr (Or.inr ⟨hz', hw'⟩)
      · exact Or.inl (hz'.trans hw'.symm)
    · have hmul : ((z : ℂ).re - (w : ℂ).re) * (z : ℂ).im = 0 := by
        rw [← him] at hprod
        nlinarith
      have hre := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz)
      exact Or.inl (Circle.ext (Complex.ext hre him))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext i; fin_cases i <;> simp [family]
    · ext i; fin_cases i <;> simp [family]

/-- Equivalent collision statement with the diagonal removed. -/
theorem family_zero_double_pair (z w : Circle) (hzw : z ≠ w) :
    family 0 z = family 0 w ↔
      (z = 1 ∧ w = -1) ∨ (z = -1 ∧ w = 1) := by
  rw [family_zero_eq_iff]
  simp [hzw]

/-- Joint manifold smoothness in the height and circle variables. -/
theorem family_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : ℝ × Circle => family p.1 p.2) := by
  have hz : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (p.2 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd
  have hre : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => (p.2 : ℂ).re) :=
    Complex.reCLM.contMDiff.comp hz
  have him : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => (p.2 : ℂ).im) :=
    Complex.imCLM.contMDiff.comp hz
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_const.mul hre).mul him
  · exact him
  · exact contMDiff_fst.mul hre

/-- Each height slice is smooth on the genuine circle manifold. -/
theorem family_slice_contMDiff (h : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (family h) :=
  family_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- Every nonzero-height slice is a topological closed embedding. -/
theorem family_isClosedEmbedding {h : ℝ} (hh : h ≠ 0) :
    Topology.IsClosedEmbedding (family h) :=
  (family_slice_contMDiff h).continuous.isClosedEmbedding (family_injective hh)
/-- The same family in the usual angular parametrization of the circle. -/
def angular (h θ : ℝ) : Space := family h (Circle.exp θ)

/-- Explicit angular coordinates, used to calculate actual derivatives. -/
theorem angular_eq (h θ : ℝ) :
    angular h θ = ![2 * Real.cos θ * Real.sin θ, Real.sin θ, h * Real.cos θ] := by
  ext i
  fin_cases i <;>
    simp [angular, family, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The angular velocity of a slice. -/
def angularVelocity (h θ : ℝ) : Space :=
  ![2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2), Real.cos θ, -(h * Real.sin θ)]

/-- Every displayed angular velocity is the genuine derivative of its curve. -/
theorem angular_hasDerivAt (h θ : ℝ) :
    HasDerivAt (angular h) (angularVelocity h θ) θ := by
  rw [show angular h = fun t =>
    ![2 * Real.cos t * Real.sin t, Real.sin t, h * Real.cos t] by
      funext t; exact angular_eq h t]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun t => 2 * Real.cos t * Real.sin t)
      (2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ
    convert ((Real.hasDerivAt_cos θ).const_mul 2).mul (Real.hasDerivAt_sin θ) using 1 <;>
      ring
  · simpa [angularVelocity] using Real.hasDerivAt_sin θ
  · simpa [angularVelocity] using (Real.hasDerivAt_cos θ).const_mul h

/-- Every slice is regular in angular coordinates, including the singular slice. -/
theorem angularVelocity_ne_zero (h θ : ℝ) : angularVelocity h θ ≠ 0 := by
  intro heq
  have hc : Real.cos θ = 0 := congrFun heq 1
  have hzero : 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0 := congrFun heq 0
  have htrig := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- The height velocity at a fixed source point. -/
def timeVelocity (z : Circle) : Space := ![0, 0, (z : ℂ).re]

/-- The time velocity is the actual derivative with respect to height. -/
theorem time_hasDerivAt (z : Circle) (h : ℝ) :
    HasDerivAt (fun t => family t z) (timeVelocity z) h := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa [family, timeVelocity] using (hasDerivAt_id h).mul_const (z : ℂ).re

/-- The two branch tangents and their relative height velocity at the double point. -/
def crossingFrame : Fin 3 → Space :=
  ![angularVelocity 0 0, angularVelocity 0 Real.pi,
    timeVelocity 1 - timeVelocity (-1)]

/-- Coordinate form of the frame of actual derivative vectors. -/
theorem crossingFrame_eq :
    crossingFrame = (!![2, 1, 0; 2, -1, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [crossingFrame, angularVelocity, timeVelocity]

/-- The event has a nonzero determinant. -/
theorem crossing_velocity_det : Matrix.det crossingFrame = -8 := by
  rw [crossingFrame_eq, Matrix.det_fin_three]
  norm_num

/-- The branch velocities and relative time velocity form a transverse frame. -/
theorem crossingFrame_linearIndependent : LinearIndependent ℝ crossingFrame := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [crossing_velocity_det]
  norm_num

/-- The first branch really passes through the source point `1`. -/
@[simp] theorem angular_source_zero : Circle.exp 0 = 1 := Circle.exp_zero

/-- The second branch really passes through the source point `-1`. -/
theorem angular_source_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The frame can be stated entirely using derivatives of the actual family. -/
theorem actual_derivatives_linearIndependent :
    LinearIndependent ℝ
      ![deriv (angular 0) 0, deriv (angular 0) Real.pi,
        deriv (fun t => family t 1) 0 - deriv (fun t => family t (-1)) 0] := by
  simpa only [(angular_hasDerivAt 0 0).deriv,
    (angular_hasDerivAt 0 Real.pi).deriv,
    (time_hasDerivAt 1 0).deriv, (time_hasDerivAt (-1) 0).deriv,
    crossingFrame] using crossingFrame_linearIndependent

end KnotHolonomy.Unknotting.PolynomialCrossing




