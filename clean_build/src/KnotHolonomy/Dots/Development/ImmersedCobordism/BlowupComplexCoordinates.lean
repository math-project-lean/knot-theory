import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointSiteExterior
import Mathlib.Analysis.Complex.Basic

/-!
# Fixed actual Euclidean/complex coordinates for the local blow-up model

The real order is exactly (Re z0, Im z0, Re z1, Im z1). The equivalence is
continuous linear, not an isometry for the default max norm on C×C.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The fixed standard E4 coordinates, grouped into their ordered complex planes. -/
def complexCoordinates : E4 ≃L[ℝ] ℂ × ℂ :=
  splitFour.trans (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.prodCongr
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv)

/-- The realification of the two complex coordinates in their fixed order. -/
def complexFour : (ℂ × ℂ) ≃L[ℝ] E4 := complexCoordinates.symm

theorem complexFour_coordinates (z : ℂ × ℂ) :
    complexFour z = WithLp.toLp 2 ![z.1.re, z.1.im, z.2.re, z.2.im] := by
  ext i
  fin_cases i <;> rfl

theorem complexCoordinates_apply (v : E4) :
    complexCoordinates v = (v 0 + v 1 * Complex.I, v 2 + v 3 * Complex.I) := by
  ext <;> simp [complexCoordinates, splitFour, Complex.orthonormalBasisOneI_repr_symm_apply] <;> rfl

@[simp] theorem complexCoordinates_complexFour (z : ℂ × ℂ) : complexCoordinates (complexFour z) = z :=
  complexCoordinates.apply_symm_apply z

@[simp] theorem complexFour_complexCoordinates (v : E4) : complexFour (complexCoordinates v) = v :=
  complexCoordinates.symm_apply_apply v

/-- The physical squared radius is the sum of complex norm squares, not max squared. -/
theorem complexFour_norm_sq (z : ℂ × ℂ) :
    ‖complexFour z‖ ^ 2 = Complex.normSq z.1 + Complex.normSq z.2 := by
  rw [complexFour_coordinates, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, Complex.normSq_apply, pow_two]
  ring

@[simp] theorem complexCoordinates_sourcePlane (u : E2) :
    complexCoordinates (sourcePlane u) = (Complex.orthonormalBasisOneI.repr.symm u, 0) := by
  change (Complex.orthonormalBasisOneI.repr.symm (splitFour (sourcePlane u)).1,
    Complex.orthonormalBasisOneI.repr.symm (splitFour (sourcePlane u)).2) = _
  rw [splitFour_sourcePlane]
  simp

@[simp] theorem complexCoordinates_secondPlane (u : E2) :
    complexCoordinates (secondPlane u) = (0, Complex.orthonormalBasisOneI.repr.symm u) := by
  change (Complex.orthonormalBasisOneI.repr.symm (splitFour (secondPlane u)).1,
    Complex.orthonormalBasisOneI.repr.symm (splitFour (secondPlane u)).2) = _
  rw [splitFour_secondPlane]
  simp

/-- These four literal vectors establish the standard complex-to-real orientation
convention; no ambient sign of a negative double-point chart is changed. -/
theorem complexFour_standard_basis :
    (fun i : Fin 4 => complexFour (![((1 : ℂ), 0), (Complex.I, 0), (0, 1), (0, Complex.I)] i)) =
      (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  funext i
  simp only [EuclideanSpace.basisFun_apply]
  rw [complexFour_coordinates]
  ext j
  fin_cases i <;> fin_cases j <;> norm_num

end KnotHolonomy.Dots.Development.ImmersedCobordism
