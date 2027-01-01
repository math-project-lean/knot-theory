import P046CompositionAlgebra
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08Schwartz

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Elementwise
open MeasureTheory Filter Set

namespace P046.Composition
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier

abbrev RealFibre (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev RealMat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

/-- The original E08 real coefficient injection is exactly I07's scalar extension. -/
theorem complexify_original (r : ℕ) (v : RealFibre r) :
    coefficientComplexify r v = I07FourierCore.complexifyVector v := rfl

theorem complexify_action (r : ℕ) (A : RealMat r) (v : RealFibre r) :
    action r (I07FourierCore.complexifyMatrix A) (coefficientComplexify r v) =
      coefficientComplexify r (Matrix.toEuclideanLin A v) :=
  I07FourierCore.matrixAction_complexify A v

def realDifferential {d r : ℕ} (C : Fin d → Point d → RealMat r)
    (C₀ : Point d → RealMat r) (u : Point d → RealFibre r) (x : Point d) : RealFibre r :=
  (∑ j, Matrix.toEuclideanLin (C j x)
    (fderiv ℝ u x (EuclideanSpace.single j 1))) + Matrix.toEuclideanLin (C₀ x) (u x)

/-- Scalar extension commutes with the same differential operator on a real
field. This reads the Fourier calculation back into the original real fibre. -/
theorem differential_complexify {d r : ℕ} (C : Fin d → Point d → RealMat r)
    (C₀ : Point d → RealMat r) (u : Point d → RealFibre r) (x : Point d)
    (hu : DifferentiableAt ℝ u x) :
    differential (I07FourierCore.complexifyCoefficients C)
      (fun y => I07FourierCore.complexifyMatrix (C₀ y))
      (fun y => coefficientComplexify r (u y)) x =
        coefficientComplexify r (realDifferential C C₀ u x) := by
  have hd : HasFDerivAt (fun y => coefficientComplexify r (u y))
      ((coefficientComplexify r).toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
    (coefficientComplexify r).toContinuousLinearMap.hasFDerivAt.comp x hu.hasFDerivAt
  unfold differential
  rw [hd.fderiv, leadingEvaluation_apply]
  simp only [ContinuousLinearMap.comp_apply, I07FourierCore.complexifyCoefficients,
    LinearIsometry.coe_toContinuousLinearMap, complexify_action,
    realDifferential, map_add, map_sum]

theorem realPart_differential_complexify {d r : ℕ}
    (C : Fin d → Point d → RealMat r) (C₀ : Point d → RealMat r)
    (u : Point d → RealFibre r) (x : Point d) (hu : DifferentiableAt ℝ u x) :
    coefficientRealPart r
      (differential (I07FourierCore.complexifyCoefficients C)
        (fun y => I07FourierCore.complexifyMatrix (C₀ y))
        (fun y => coefficientComplexify r (u y)) x) = realDifferential C C₀ u x := by
  rw [differential_complexify C C₀ u x hu, coefficientRealPart_complexify]

/-- Literal value of the Schwartz complexification already used by E08. -/
theorem original_real_test_complexification {d r : ℕ}
    (u : SchwartzMap (Point d) (RealFibre r)) (x : Point d) :
    complexifySchwartz d r u x = I07FourierCore.complexifyVector (u x) := rfl

theorem realPart_action (r : ℕ) (A : RealMat r) (v : Fibre r) :
    coefficientRealPart r (action r (I07FourierCore.complexifyMatrix A) v) =
      Matrix.toEuclideanLin A (coefficientRealPart r v) := by
  ext i
  change (I07FourierCore.matrixAction (I07FourierCore.complexifyMatrix A) v i).re = _
  rw [I07FourierCore.matrixAction_coordinates]
  simp [I07FourierCore.complexifyMatrix, coefficientRealPart,
    coefficientRealPartLinear, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]

/-- Real-part readback works for the actual Fourier integral itself, with no
pointwise-reality or compact-support premise imposed on its output. -/
theorem differential_realPart {d r : ℕ} (C : Fin d → Point d → RealMat r)
    (C₀ : Point d → RealMat r) (v : Point d → Fibre r) (x : Point d)
    (hv : DifferentiableAt ℝ v x) :
    coefficientRealPart r (differential (I07FourierCore.complexifyCoefficients C)
      (fun y => I07FourierCore.complexifyMatrix (C₀ y)) v x) =
      realDifferential C C₀ (fun y => coefficientRealPart r (v y)) x := by
  have hd : HasFDerivAt (fun y => coefficientRealPart r (v y))
      ((coefficientRealPart r).comp (fderiv ℝ v x)) x :=
    (coefficientRealPart r).hasFDerivAt.comp x hv.hasFDerivAt
  unfold differential realDifferential
  rw [hd.fderiv, leadingEvaluation_apply]
  simp only [map_add, map_sum, I07FourierCore.complexifyCoefficients,
    ContinuousLinearMap.comp_apply, realPart_action]

end P046.Composition
