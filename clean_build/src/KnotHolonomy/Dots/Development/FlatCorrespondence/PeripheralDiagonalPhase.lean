import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianStabilizer
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverPhase
import KnotHolonomy.Dots.Development.SmoothTorusDescent.LocalLift

/-! The actual full-SU2 centralizer of a prescribed noncentral diagonal
meridian, retaining the literal circle phase. This is the algebraic boundary
for a collar normalization; no collar gauge or preferred longitude is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SmoothTorusDescent
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Commutation with the actual H matrix kills both off-diagonal entries. -/
theorem matrix_commute_H_offDiagonal (B : Matrix2) (h : B * H = H * B) :
    B 0 1 = 0 ∧ B 1 0 = 0 := by
  have h01 := congrArg (fun C : Matrix2 => C 0 1) h
  have h10 := congrArg (fun C : Matrix2 => C 1 0) h
  simp [H, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  constructor
  · have hz : (2 * Complex.I) * B 0 1 = 0 := by linear_combination -h01
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · have hz : (2 * Complex.I) * B 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- A diagonal actual SU2 matrix has a unit upper entry, derived from its
unitarity, and its lower entry is its actual inverse, derived from determinant1. -/
theorem su2_diagonal_entries (U : SU2)
    (h01 : (U : Matrix2) 0 1 = 0) (h10 : (U : Matrix2) 1 0 = 0) :
    ‖(U : Matrix2) 0 0‖ = 1 ∧ (U : Matrix2) 1 1 = ((U : Matrix2) 0 0)⁻¹ := by
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  have hh := congrArg (fun C : Matrix2 => C 0 0) (Matrix.mem_unitaryGroup_iff.mp hu)
  have ha : (U : Matrix2) 0 0 * star ((U : Matrix2) 0 0) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using hh
  have hn : ‖(U : Matrix2) 0 0‖ * ‖(U : Matrix2) 0 0‖ = 1 := by
    simpa only [norm_mul, norm_star, norm_one] using congrArg norm ha
  have hab : (U : Matrix2) 0 0 * (U : Matrix2) 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, h01, h10, zero_mul, sub_zero] using hd
  exact ⟨by nlinarith [norm_nonneg ((U : Matrix2) 0 0)], eq_inv_of_mul_eq_one_right hab⟩

/-- The true circle phase of an SU2 element commuting with a supplied
noncentral diagonal meridian. It is the actual upper matrix entry. -/
def peripheralDiagonalPhase (U : SU2) (θ : ℝ) (hθ : Real.sin θ ≠ 0)
    (hU : Commute U (SU2Characters.meridian θ)) : Circle := by
  have hc : (U : Matrix2) * H = H * (U : Matrix2) :=
    (commute_meridian_iff_commute_H θ hθ (U : Matrix2)).mp
      (congrArg (fun g : SU2 => (g : Matrix2)) hU.eq)
  have ho := matrix_commute_H_offDiagonal U hc
  exact ⟨(U : Matrix2) 0 0, mem_sphere_zero_iff_norm.mpr (su2_diagonal_entries U ho.1 ho.2).1⟩

@[simp] theorem peripheralDiagonalPhase_coe (U : SU2) (θ : ℝ) (hθ : Real.sin θ ≠ 0)
    (hU : Commute U (SU2Characters.meridian θ)) :
    (peripheralDiagonalPhase U θ hθ hU : ℂ) = (U : Matrix2) 0 0 := rfl

/-- Literal full-SU2 recovery from the actual circle phase, including the
center. No adjoint representation is used in this identity. -/
theorem peripheralDiagonalPhase_recovers (U : SU2) (θ : ℝ) (hθ : Real.sin θ ≠ 0)
    (hU : Commute U (SU2Characters.meridian θ)) :
    circleDiagonal (peripheralDiagonalPhase U θ hθ hU) = U := by
  have hc : (U : Matrix2) * H = H * (U : Matrix2) :=
    (commute_meridian_iff_commute_H θ hθ (U : Matrix2)).mp
      (congrArg (fun g : SU2 => (g : Matrix2)) hU.eq)
  obtain ⟨h01, h10⟩ := matrix_commute_H_offDiagonal U hc
  have hd := (su2_diagonal_entries U h01 h10).2
  apply Subtype.ext
  rw [circleDiagonal_coe, peripheralDiagonalPhase_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, hd]

end KnotHolonomy.Dots.Development.FlatCorrespondence
