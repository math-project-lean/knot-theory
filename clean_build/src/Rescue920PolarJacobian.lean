import Repair809RegisteredLocality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920.Native909
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def finTwoPairLinear : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun u := (u 0,u 1)
  invFun p := ![p.1,p.2]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' u v := rfl
  map_smul' r u := rfl

def polarCoordinateDerivative (p : ℝ × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.comp
    ((polarDerivative p).toLinearMap.comp finTwoPairLinear.toLinearMap)

/-- Matrix of the ACTUAL retained polarDerivative in fixed ordered real
coordinates, not a replacement power-map differential. -/
theorem polarCoordinateDerivative_matrix (p : ℝ × ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (polarCoordinateDerivative p) =
    !![(circlePoint (Circle.exp p.2)).ofLp 0, -p.1 * (circlePoint (Circle.exp p.2)).ofLp 1;
       (circlePoint (Circle.exp p.2)).ofLp 1, p.1 * (circlePoint (Circle.exp p.2)).ofLp 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [ polarCoordinateDerivative,finTwoPairLinear,
      polarDerivative_apply,quarterTurn]

theorem polarCoordinateDerivative_det_formula (p : ℝ × ℝ) :
    (polarCoordinateDerivative p).det = p.1 *
      ((circlePoint (Circle.exp p.2)).ofLp 0 ^ 2 + (circlePoint (Circle.exp p.2)).ofLp 1 ^ 2) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),polarCoordinateDerivative_matrix]
  rw [Matrix.det_fin_two]
  change (circlePoint (Circle.exp p.2)).ofLp 0 * (p.1 * (circlePoint (Circle.exp p.2)).ofLp 0) -
    (-p.1 * (circlePoint (Circle.exp p.2)).ofLp 1) * (circlePoint (Circle.exp p.2)).ofLp 1 = _
  ring

theorem polarUnit_coordinates_norm (θ : ℝ) :
    (circlePoint (Circle.exp θ)).ofLp 0 ^ 2 + (circlePoint (Circle.exp θ)).ofLp 1 ^ 2 = 1 := by
  have hn : ‖circlePoint (Circle.exp θ)‖ = 1 := by
    simpa only [polarPoint,one_smul,abs_one] using polarPoint_norm (1,θ)
  have h := EuclideanSpace.norm_sq_eq (circlePoint (Circle.exp θ))
  rw [hn] at h
  simpa only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,one_pow] using h.symm

/-- The actual polar Jacobian is the positive radius, independent of angle. -/
theorem polarCoordinateDerivative_det (p : ℝ × ℝ) :
    (polarCoordinateDerivative p).det = p.1 := by
  rw [polarCoordinateDerivative_det_formula,polarUnit_coordinates_norm,mul_one]

#print axioms polarCoordinateDerivative_det
#print axioms polarCoordinateDerivative_matrix
#print axioms polarCoordinateDerivative_det_formula
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920.Native909
