import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
/-- Actual oriented determinant in the standard normal (real,imaginary) frame. -/
def normalDet (L : ℂ →L[ℝ] ℂ) : ℝ :=
  (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re

theorem first_column_ne_zero (L : ℂ →L[ℝ] ℂ) (h : 0 < normalDet L) : L 1 ≠ 0 := by
  intro hz
  simp [normalDet,hz] at h

/-- Orientation-preserving column straightening: no spectral decomposition is assumed. -/
def linearStraightening (L : ℂ →L[ℝ] ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (1-t) • L z + t • (L 1*z)

theorem linear_expansion (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z=z.re • L 1+z.im • L Complex.I := by
  have hz : z=z.re • (1:ℂ)+z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add,map_smul,map_smul]

theorem linearStraightening_nonzero (L : ℂ →L[ℝ] ℂ) (h : 0 < normalDet L)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (z : ℂ) (hz : z ≠ 0) :
    linearStraightening L t z ≠ 0 := by
  intro he
  have hu := first_column_ne_zero L h
  have hn : 0 < (L 1).re^2+(L 1).im^2 := by
    by_contra hn
    have hr : (L 1).re=0 := by nlinarith [sq_nonneg (L 1).re,sq_nonneg (L 1).im]
    have hi : (L 1).im=0 := by nlinarith [sq_nonneg (L 1).re,sq_nonneg (L 1).im]
    exact hu (Complex.ext hr hi)
  have hp : 0 < (1-t)*normalDet L+t*((L 1).re^2+(L 1).im^2) := by
    by_cases ht0 : t=0
    · simp [ht0,h]
    · have htpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt h),mul_pos htpos hn]
  unfold linearStraightening at he
  rw [linear_expansion L z] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,Complex.mul_re,Complex.mul_im,
    Complex.zero_re,Complex.zero_im,smul_eq_mul] at hr hi
  have hzi : z.im=0 := by
    have hx : z.im*((1-t)*normalDet L+t*((L 1).re^2+(L 1).im^2))=0 := by
      dsimp [normalDet]
      linear_combination (L 1).re * hi - (L 1).im * hr
    exact (mul_eq_zero.mp hx).resolve_right (ne_of_gt hp)
  have hzr : z.re=0 := by
    rw [hzi] at hr hi
    have hxr : z.re*(L 1).re=0 := by nlinarith
    have hxi : z.re*(L 1).im=0 := by nlinarith
    by_contra hzr
    have hur := (mul_eq_zero.mp hxr).resolve_left hzr
    have hui := (mul_eq_zero.mp hxi).resolve_left hzr
    exact hu (Complex.ext hur hui)
  exact hz (Complex.ext hzr hzi)
#print axioms linearStraightening_nonzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
