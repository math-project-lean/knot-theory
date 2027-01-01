import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
SOURCE-FIRST / UNBUILT. Finite determinant cancellation needed for the
SAME actual chart Gram density. G is the coordinate metric Gram matrix;
A changes that coordinate frame to a POSITIVELY oriented orthonormal
frame, so A.transpose*G*A=1. The normalization detA*sqrt(detG)=1 is
PROVED, not a premise. These are finite algebra helper inputs, NOT new
original SOURCE assumptions: the actual metric/frame construction must
supply positivity and its Gram equation at its existing local scope.
No arbitrary global positive physical frame or axis identification.

The second head works for actual real/complex coefficient values and
supplies rho times orthonormal top coefficient = coordinate coefficient
once actual alternating multilinearity gives tau(eA)=detA•tau(e).
It does not assert that step for arbitrary ordered tensor arrays.
No1/n appears here. Only the separate existing normalized physical
measure supplies one1/n; no projector averaging is imported.
Actual cornerChartMeasure coupling, genuine compact integrability and
all-slot form transport are separate consumers. No ordinary full-axis
metric volume/Raw replacement/aFlat/fullLS/PD completion. ChildLean0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261114.PositiveGramDensityCancellation074

/-- Determinants of the actual positive orthonormalization equation fix
the density exactly. The sign uses detA>0, never an absolute-value guess. -/
theorem positiveGram_density_cancel
    (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : 0 < G.det) (hA : 0 < A.det)
    (horth : A.transpose * G * A = 1) :
    A.det * Real.sqrt G.det = 1 := by
  have hdet := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hs : (Real.sqrt G.det) ^ 2 = G.det := Real.sq_sqrt hG.le
  have hsquare : (A.det * Real.sqrt G.det) ^ 2 = 1 := by
    calc
      _ = A.det * G.det * A.det := by rw [mul_pow, hs]; ring
      _ = 1 := hdet
  apply (sq_eq_sq₀ (mul_nonneg hA.le (Real.sqrt_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 1)).mp
  simpa only [one_pow] using hsquare

/-- Multiply the actual top coefficient by rho only once. This is scalar
module algebra and adds no Hermitian/trace/ordered2 normalization. -/
theorem positiveGram_topCoefficient_cancel
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : 0 < G.det) (hA : 0 < A.det)
    (horth : A.transpose * G * A = 1) (c : V) :
    Real.sqrt G.det • (A.det • c) = c := by
  calc
    _ = (A.det * Real.sqrt G.det) • c := by rw [smul_smul, mul_comm]
    _ = c := by rw [positiveGram_density_cancel G A hG hA horth, one_smul]

end KnotHolonomy.ContractRevision20261114.PositiveGramDensityCancellation074
