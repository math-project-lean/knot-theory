import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic

/-!
A single retained complex rank-two column suffices for the needed residue
sign. Scalar-diagonal approximants force the weighted off-diagonal entry
to vanish. The ORIGINAL square=-id then makes the first column eigenvalue
+i or -i. Weight zero is handled internally. No trace normalization,
choice of positive residue, or change of physical frame is used.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261031.FixedScalarResidueColumn

abbrev Column := EuclideanSpace ℂ (Fin 2)

def firstUnit : Column := EuclideanSpace.basisFun (Fin 2) ℂ 0

def diagonalColumn (a : ℝ) : Column := ((a : ℂ)*Complex.I) • firstUnit

@[simp] theorem firstUnit_zero : firstUnit 0 = 1 := by
  simp [firstUnit,EuclideanSpace.basisFun_apply]

@[simp] theorem firstUnit_one : firstUnit 1 = 0 := by
  simp [firstUnit,EuclideanSpace.basisFun_apply]

/-- The scalar entry is read with its original factor one. -/
theorem diagonalColumn_im_bound (a c : ℝ) (v : Column) :
    |a+c*(v 0).im| ≤ ‖diagonalColumn a+c • v‖ := by
  have h := (Complex.abs_im_le_norm ((diagonalColumn a+c • v) 0)).trans
    (PiLp.norm_apply_le (diagonalColumn a+c • v) 0)
  simpa [diagonalColumn,Complex.real_smul] using h

/-- Only the first physical column is needed. Every approximant is an
actual scalar-diagonal column; its scalar value need not converge first. -/
theorem weighted_axis_offdiag_zero (c : ℝ) (v0 : Column)
    (happrox : ∀ epsilon : ℝ, 0 < epsilon → ∃ (a : ℝ) (v : Column),
      ‖v-v0‖ < epsilon ∧ ‖diagonalColumn a+c • v‖ < epsilon) :
    c • v0 1 = (0 : ℂ) := by
  by_contra hne
  have hn : 0 < ‖c • v0 1‖ := norm_pos_iff.mpr hne
  have hc : 0 < |c|+1 := by positivity
  let epsilon := ‖c • v0 1‖ / (2*(|c|+1))
  have hepsilon : 0 < epsilon := div_pos hn (by positivity)
  obtain ⟨a,v,hv,ha⟩ := happrox epsilon hepsilon
  have heq : c • v0 1 = c • ((v0-v) 1) + (diagonalColumn a+c • v) 1 := by
    simp [diagonalColumn,smul_sub]
  have hb : ‖c • v0 1‖ ≤ |c| * ‖v0-v‖+‖diagonalColumn a+c • v‖ := by
    calc
      ‖c • v0 1‖ = ‖c • ((v0-v) 1)+(diagonalColumn a+c • v) 1‖ := congrArg norm heq
      _ ≤ ‖c • ((v0-v) 1)‖+‖(diagonalColumn a+c • v) 1‖ := norm_add_le _ _
      _ ≤ |c| * ‖v0-v‖+‖diagonalColumn a+c • v‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v0-v) 1)
          (abs_nonneg c)) (PiLp.norm_apply_le (diagonalColumn a+c • v) 1)
  have hv' : ‖v0-v‖ ≤ epsilon := by rw [norm_sub_rev]; exact hv.le
  have hsmall : ‖c • v0 1‖ < (|c|+1)*epsilon := by
    calc
      ‖c • v0 1‖ ≤ |c| * ‖v0-v‖+‖diagonalColumn a+c • v‖ := hb
      _ < |c| * epsilon+epsilon := add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hv' (abs_nonneg c)) ha
      _ = (|c|+1)*epsilon := by ring
  have hhalf : (|c|+1)*epsilon = ‖c • v0 1‖/2 := by
    dsimp [epsilon]
    field_simp
    <;> ring
  rw [hhalf] at hsmall
  linarith

/-- The original square=-id determines the first eigenvalue once the
other entry of that column vanishes. No positive axis is selected. -/
theorem firstColumn_eigen_sign (T : Column →L[ℂ] Column)
    (hsquare : ∀ v : Column, T (T v) = -v)
    (hzero : T firstUnit 1 = 0) :
    ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧
      T firstUnit = ((sign : ℂ)*Complex.I) • firstUnit := by
  let lambda : ℂ := T firstUnit 0
  have hcol : T firstUnit = lambda • firstUnit := by
    ext i
    fin_cases i
    · simp [lambda]
    · simp [hzero]
  have hs := congrArg (fun v : Column => v 0) (hsquare firstUnit)
  rw [hcol,map_smul,hcol] at hs
  have hsq : lambda^2 = -(1 : ℂ) := by
    simpa only [PiLp.smul_apply,firstUnit_zero,smul_eq_mul,mul_one,
      PiLp.neg_apply,firstUnit_zero,pow_two] using hs
  have hcases : lambda=Complex.I ∨ lambda= -Complex.I :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans Complex.I_sq.symm)
  rcases hcases with hp | hm
  · refine ⟨1,Or.inl rfl,?_⟩
    simpa only [Complex.ofReal_one,one_mul,hp] using hcol
  · refine ⟨-1,Or.inr rfl,?_⟩
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,hm] using hcol

/-- The zero-weight case and both eigenvalue signs are internal. The
conclusion is deliberately weighted, so it remains valid at c=0. -/
theorem weighted_firstColumn_eigen_sign (c : ℝ) (T : Column →L[ℂ] Column)
    (hsquare : ∀ v : Column, T (T v) = -v)
    (happrox : ∀ epsilon : ℝ, 0 < epsilon → ∃ (a : ℝ) (v : Column),
      ‖v-T firstUnit‖ < epsilon ∧ ‖diagonalColumn a+c • v‖ < epsilon) :
    ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧
      c • T firstUnit = diagonalColumn (c*sign) := by
  by_cases hc : c=0
  · exact ⟨1,Or.inl rfl,by simp [hc,diagonalColumn]⟩
  have hz := weighted_axis_offdiag_zero c (T firstUnit) happrox
  have hzero : T firstUnit 1 = 0 := (smul_eq_zero.mp hz).resolve_left hc
  obtain ⟨sign,hsign,hcol⟩ := firstColumn_eigen_sign T hsquare hzero
  refine ⟨sign,hsign,?_⟩
  rw [hcol]
  ext i
  simp [diagonalColumn,Complex.real_smul]
  ring

/-- One retained first-column identity suffices to estimate the original
scalar coefficient; no whole-matrix positive-axis equality is needed. -/
theorem diagonalColumn_axis_transfer_bound (a c sign : ℝ) (v v0 : Column)
    (haxis : c • v0 = diagonalColumn (c*sign)) :
    |a+c*sign| ≤ ‖diagonalColumn a+c • v‖+|c| * ‖v-v0‖ := by
  have him := congrArg (fun w : Column => (w 0).im) haxis
  simp [diagonalColumn,Complex.real_smul] at him
  have hweighted : c * (v0 0).im = c * sign := by
    rcases him with hs | hc
    · rw [hs]
    · simp only [hc,zero_mul]
  have hb := diagonalColumn_im_bound a c v0
  rw [hweighted] at hb
  have heq : diagonalColumn a+c • v0 =
      (diagonalColumn a+c • v)+c • (v0-v) := by
    rw [smul_sub]
    abel
  calc
    |a+c*sign| ≤ ‖diagonalColumn a+c • v0‖ := hb
    _ = ‖(diagonalColumn a+c • v)+c • (v0-v)‖ := congrArg norm heq
    _ ≤ ‖diagonalColumn a+c • v‖+‖c • (v0-v)‖ := norm_add_le _ _
    _ = ‖diagonalColumn a+c • v‖+|c| * ‖v-v0‖ := by
      rw [norm_smul,Real.norm_eq_abs,norm_sub_rev]

#print axioms diagonalColumn_im_bound
#print axioms weighted_axis_offdiag_zero
#print axioms firstColumn_eigen_sign
#print axioms weighted_firstColumn_eigen_sign
#print axioms diagonalColumn_axis_transfer_bound
end KnotHolonomy.ContractRevision20261031.FixedScalarResidueColumn
end
