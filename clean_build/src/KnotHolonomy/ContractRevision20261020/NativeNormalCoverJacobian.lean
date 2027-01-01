import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeDuality
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-! The true Jacobian and change of variables of the ORIGINAL
radius-preserving normal cover. The degree multiplies angle, while radius
is unchanged. All derivatives are those of that same retained map. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverJacobian
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

theorem actualConeMetric_coordinates (nu : ℝ) (z u v : E2) :
    metric nu z u v = ∑ i : Fin 2, ∑ j : Fin 2,
      metricMatrix nu z i j * u i * v j := by
  have hu : (∑ i : Fin 2, u i • EuclideanSpace.single i 1) = u := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr u
  have hv : (∑ i : Fin 2, v i • EuclideanSpace.single i 1) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  conv_lhs => rw [← hu, ← hv]
  simp [metric, metricMatrix, map_sum, map_add, map_smul, smul_eq_mul,
    Fin.sum_univ_succ]
  ring

def actualCoverDerivativeMatrix (nu : ℕ) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ (coverMap nu) z).toLinearMap

theorem actualCoverDerivativeMatrix_apply (nu : ℕ) (z : E2) (i j : Fin 2) :
    actualCoverDerivativeMatrix nu z i j =
      fderiv ℝ (coverMap nu) z (EuclideanSpace.single j 1) i := by
  simp only [actualCoverDerivativeMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rfl

theorem actualCoverDerivative_metric_congruence (nu : ℕ) (hnu : 0 < nu)
    (z : E2) (hz : z ≠ 0) :
    (actualCoverDerivativeMatrix nu z).transpose * metricMatrix (nu : ℝ) (coverMap nu z) *
      actualCoverDerivativeMatrix nu z = 1 := by
  ext i j
  calc
    _ = ∑ a : Fin 2, ∑ b : Fin 2,
        metricMatrix (nu : ℝ) (coverMap nu z) a b *
          fderiv ℝ (coverMap nu) z (EuclideanSpace.single i 1) a *
          fderiv ℝ (coverMap nu) z (EuclideanSpace.single j 1) b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        actualCoverDerivativeMatrix_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = metric (nu : ℝ) (coverMap nu z)
        (fderiv ℝ (coverMap nu) z (EuclideanSpace.single i 1))
        (fderiv ℝ (coverMap nu) z (EuclideanSpace.single j 1)) :=
      (actualConeMetric_coordinates _ _ _ _).symm
    _ = _ := by
      rw [coverMap_metric_pullback (Nat.ne_of_gt hnu) hz]
      simpa only [EuclideanSpace.basisFun_apply, Matrix.one_apply] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite i j

/-- Exact absolute Jacobian, derived from the same map's proved cone
metric pullback and the actual cone determinant. -/
theorem actualCoverMap_abs_det_fderiv (nu : ℕ) (hnu : 0 < nu)
    (z : E2) (hz : z ≠ 0) :
    |(fderiv ℝ (coverMap nu) z).det| = (nu : ℝ) := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  have hp : (0 : ℝ) < nu := by exact_mod_cast hnu
  have hd := congrArg Matrix.det (actualCoverDerivative_metric_congruence nu hnu z hz)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    metricMatrix_det (nu : ℝ) (coverMap_ne_zero nu hz), Matrix.det_one] at hd
  have hs : (actualCoverDerivativeMatrix nu z).det ^ 2 = (nu : ℝ)^2 := by
    field_simp [hn] at hd
    nlinarith [hd]
  have he : (actualCoverDerivativeMatrix nu z).det = (fderiv ℝ (coverMap nu) z).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (coverMap nu) z).toLinearMap
  rw [he] at hs
  nlinarith [sq_abs ((fderiv ℝ (coverMap nu) z).det),
    abs_nonneg ((fderiv ℝ (coverMap nu) z).det)]

/-- Genuine Lebesgue change of variables on every actual injective
sheet. The sheet condition is geometric and applies to all integrands. -/
theorem actualCoverMap_lintegral_image (nu : ℕ) (hnu : 0 < nu)
    (S : Set E2) (hS : MeasurableSet S) (hoff : ∀ z ∈ S, z ≠ 0)
    (hinj : InjOn (coverMap nu) S) (f : E2 → ℝ≥0∞) :
    ∫⁻ y in coverMap nu '' S, f y =
      ∫⁻ z in S, (nu : ℝ≥0∞) * f (coverMap nu z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z hz => ((coverMap_contDiffAt nu (hoff z hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hinj f]
  apply setLIntegral_congr_fun hS
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ (coverMap nu) z).det| * f (coverMap nu z) =
    (nu : ℝ≥0∞) * f (coverMap nu z)
  rw [actualCoverMap_abs_det_fderiv nu hnu z (hoff z hz), ENNReal.ofReal_natCast]

#print axioms actualCoverMap_abs_det_fderiv
#print axioms actualCoverMap_lintegral_image

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverJacobian
