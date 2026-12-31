import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEInvariants
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Actual small-coefficient matrix Picard construction on the whole unit interval

The multiplication operator uses the existing finite-dimensional matrix norm.
The Picard bounds are proved and the existing theorem constructs an actual matrix
solution. Full SU2 membership then follows from the separately proved actual
invariants, not from a supplied group-valued solution.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise NNReal
open Set Topology Metric
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- Actual left matrix multiplication, continuously linear in both variables
with the existing elementwise norm and finite-dimensional continuity. -/
def matrixLeftMultiplication : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] (Matrix2 →L[ℝ] Matrix2) from {
    toFun := fun B => (mulLeftLinearMap (Fin 2) ℝ B).toContinuousLinearMap
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro U
      exact add_mul A B U
    map_smul' := by
      intro r B
      apply ContinuousLinearMap.ext
      intro U
      exact Matrix.smul_mul r B U
  }).toContinuousLinearMap

@[simp] theorem matrixLeftMultiplication_apply (B U : Matrix2) :
    matrixLeftMultiplication B U = B * U := rfl

/-- The actual matrix ODE satisfies every Picard hypothesis on [0,1] when the
actual multiplication-operator coefficient is bounded by one half. -/
theorem matrixODE_isPicardLindelof (B : ℝ → Matrix2)
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖matrixLeftMultiplication (B t)‖ ≤ 1 / 2) :
    IsPicardLindelof (fun (t : ℝ) (U : Matrix2) => -(B t * U))
      (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) (1 : Matrix2)
      (‖(1 : Matrix2)‖₊ + 1) 0 (‖(1 : Matrix2)‖₊ + 1) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hb : ‖matrixLeftMultiplication (B t)‖₊ ≤ (1 / 2 : ℝ≥0) := by
      exact_mod_cast hbound t ht
    exact (((matrixLeftMultiplication (B t)).lipschitzWith.neg).weaken hb).lipschitzOnWith
  · intro U _
    have hc := ((matrixLeftMultiplication.continuous.comp_continuousOn hB).clm_apply
      (continuousOn_const (c := U))).neg
    exact hc.congr (fun _ _ => rfl)
  · intro t ht U hU
    have hnorm : ‖U‖ ≤ ‖(1 : Matrix2)‖ + 1 + ‖(1 : Matrix2)‖ := by
      calc
        ‖U‖ = ‖(U - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖U - 1‖ + ‖(1 : Matrix2)‖ := norm_add_le _ _
        _ ≤ ‖(1 : Matrix2)‖ + 1 + ‖(1 : Matrix2)‖ := by
          have hh : ‖U - 1‖ ≤ ‖(1 : Matrix2)‖ + 1 := by
            simpa only [mem_closedBall, dist_eq_norm, NNReal.coe_add, coe_nnnorm, NNReal.coe_one] using hU
          linarith
    have hmul := (matrixLeftMultiplication (B t)).le_opNorm U
    rw [matrixLeftMultiplication_apply] at hmul
    have hsmall : ‖matrixLeftMultiplication (B t)‖ * ‖U‖ ≤ (1 / 2 : ℝ) * ‖U‖ :=
      mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg U)
    simp only [norm_neg, NNReal.coe_add, coe_nnnorm, NNReal.coe_one]
    nlinarith
  · norm_num

/-- Genuine matrix ODE existence and actual full SU2 invariants on [0,1]. -/
theorem exists_matrixParallel_unitInterval (B : ℝ → Matrix2)
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖matrixLeftMultiplication (B t)‖ ≤ 1 / 2)
    (hsu : ∀ t ∈ Icc (0 : ℝ) 1, B t ∈ su2) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (-(B t * U t)) (Icc (0 : ℝ) 1) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ SU2 := by
  obtain ⟨U, hinit, hU⟩ := (matrixODE_isPicardLindelof B hB hbound).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨U, hinit, hU, ?_⟩
  intro t ht
  exact matrix_parallelODE_mem_SU2 (convex_Icc (0 : ℝ) 1) B U hsu hU (by norm_num) hinit ht

end KnotHolonomy.Dots.Development.FlatCorrespondence
