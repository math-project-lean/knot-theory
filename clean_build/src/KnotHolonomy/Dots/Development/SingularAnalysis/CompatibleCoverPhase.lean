import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover
import KnotHolonomy.Family.SU2Characters

/-! Fresh full-SU2 circle and compatible-cover phase. The original meridian
and H conventions are retained. The globally defined phase at the origin is
only a totalization; no smoothness of this gauge at the axis is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family
open KnotHolonomy.Family.SU2Characters
open ReferenceConnection NormalCone

/-- A genuine full-SU2 circle element, defined using the existing positive meridian. -/
def circleDiagonal (c : Circle) : SU2 := SU2Characters.meridian (Complex.arg (c : ℂ))

/-- Its matrix coefficients are literal unit-circle coordinates, so the branch in arg is absent. -/
theorem circleDiagonal_coe (c : Circle) :
    (circleDiagonal c : Matrix2) = !![(c : ℂ), 0; 0, (c : ℂ)⁻¹] := by
  have he : Complex.exp (((c : ℂ).arg : ℂ) * Complex.I) = (c : ℂ) := by
    simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (c : ℂ)
  rw [circleDiagonal, SU2Characters.meridian_coe, SU2Characters.meridianMatrix_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [he, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

theorem circleDiagonal_one : circleDiagonal 1 = 1 := by
  apply Subtype.ext
  rw [circleDiagonal_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem circleDiagonal_mul (c d : Circle) : circleDiagonal (c*d) = circleDiagonal c * circleDiagonal d := by
  apply Subtype.ext
  change (circleDiagonal (c*d) : Matrix2) = (circleDiagonal c : Matrix2) * (circleDiagonal d : Matrix2)
  rw [circleDiagonal_coe, circleDiagonal_coe, circleDiagonal_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_rev, mul_comm]

/-- The actual full-SU2 diagonal circle homomorphism. -/
def circleDiagonalHom : Circle →* SU2 where
  toFun := circleDiagonal
  map_one' := circleDiagonal_one
  map_mul' := circleDiagonal_mul

/-- The full group exponential has the original positive sign, including central values. -/
theorem circleDiagonal_exp (t : ℝ) : circleDiagonal (Circle.exp t) = SU2Characters.meridian t := by
  apply Subtype.ext
  rw [circleDiagonal_coe, SU2Characters.meridian_coe, SU2Characters.meridianMatrix_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

/-- Literal normal unit phase on punctured E2, with a harmless group-valued totalization at zero. -/
def normalPhase (z : E2) : Circle := by
  classical
  exact if hz : z = 0 then 1 else
    ⟨normalComplexCLM (radialUnit z), by
      have he : ‖normalComplexCLM (radialUnit z)‖ = 1 := by
        change ‖Complex.orthonormalBasisOneI.repr.symm (radialUnit z)‖ = 1
        rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, radialUnit_norm hz]
      exact mem_sphere_zero_iff_norm.mpr he⟩

theorem normalPhase_coe {z : E2} (hz : z ≠ 0) :
    (normalPhase z : ℂ) = normalComplexCLM (radialUnit z) := by
  simp only [normalPhase, hz, ↓reduceDIte]

/-- The actual positive polar lift, without deleting any angular cut ray. -/
theorem normalPhase_polar {p : ℝ × ℝ} (hp : 0 < p.1) : normalPhase (polarPoint p) = Circle.exp p.2 := by
  apply Circle.ext
  rw [normalPhase_coe (polarPoint_ne_zero hp), radialUnit_polarPoint hp, normalComplexCLM_circle]

/-- The inverse full-SU2 gauge at a compatible nonnegative integer charge ell. -/
def killingGauge (ell : ℕ) (z : E2) : SU2 := circleDiagonalHom (((normalPhase z) ^ ell)⁻¹)

/-- The original H coefficient is removed with the negative exponential sign. -/
theorem killingGauge_polar (ell : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    killingGauge ell (polarPoint p) = SU2Characters.meridian (-(ell : ℝ) * p.2) := by
  rw [killingGauge, normalPhase_polar hp]
  change circleDiagonal ((Circle.exp p.2 ^ ell)⁻¹) = _
  have he : (Circle.exp p.2 ^ ell)⁻¹ = Circle.exp (-(ell : ℝ) * p.2) := by
    rw [← Circle.exp_natCast_mul, ← Circle.exp_neg]
    congr 1
    ring
  rw [he, circleDiagonal_exp]

/-- Literal smooth-away-from-axis matrix expression; no arg derivative occurs. -/
theorem killingGauge_coe {z : E2} (hz : z ≠ 0) (ell : ℕ) :
    (killingGauge ell z : Matrix2) =
      !![(normalComplexCLM (radialUnit z) ^ ell)⁻¹, 0; 0, normalComplexCLM (radialUnit z) ^ ell] := by
  rw [killingGauge]
  change (circleDiagonal ((normalPhase z ^ ell)⁻¹) : Matrix2) = _
  rw [circleDiagonal_coe]
  simp only [Circle.coe_inv, Circle.coe_pow, normalPhase_coe hz, inv_inv]

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
