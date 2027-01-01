import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombValueL2

/-! The exact coefficient-derivative correction between the original
principal expression a*d(value) and divergence(a*value). Its coefficients
and local L2 are supplied by the original geometry and SAME rough value.
The product identity differentiates only a smooth test/core value. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoulombDivergenceCorrection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualNormalCoulombCoefficientPartial (s : Completion.Surface disk) (z₀ : Model 4)
    (r j d : Fin 4) (z : Model 4) : ℝ :=
  fderiv ℝ (actualNormalCoulombCoefficient S s z₀ r j d) z
    (EuclideanSpace.basisFun (Fin 4) ℝ d)

def actualNormalCoulombDivergenceCorrection (s : Completion.Surface disk) (z₀ : Model 4)
    (r : Fin 4) (f : Fin 4 → Model 4 → ℝ) (z : Model 4) : ℝ :=
  ∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficientPartial S s z₀ r j d z * f j z

include hS in
theorem actualNormalCoulombCoefficientPartial_contDiffOn
    (s : Completion.Surface disk) (z₀ : Model 4) (r j d : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalCoulombCoefficientPartial S s z₀ r j d)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  exact ((actualNormalCoulombCoefficient_contDiffOn S hS s z₀ r j d).fderiv_of_isOpen
    (S.atlas.charts s).uniformizing_open (by simp)).clm_apply contDiffOn_const

include hS in
theorem actualNormalCoulombDivergenceCorrection_locallyL2
    (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4)
    (U : Set (Model 4))
    (hU : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (f : Fin 4 → Model 4 → ℝ) (hf : ∀ j, LocallyL2 U (f j)) :
    LocallyL2 U (actualNormalCoulombDivergenceCorrection S s z₀ r f) := by
  intro P hP hPU
  unfold actualNormalCoulombDivergenceCorrection
  apply memLp_finsetSum
  intro j hj
  apply memLp_finsetSum
  intro d hd
  exact nativeCompactContinuous_mul_memLp P hP (f j)
    (actualNormalCoulombCoefficientPartial S s z₀ r j d) (hf j P hP hPU)
    ((actualNormalCoulombCoefficientPartial_contDiffOn S hS s z₀ r j d).continuousOn.mono
      (hPU.trans hU))

include hS in
/-- Positive divergence correction, with no sign suppression. This
pointwise identity is asserted only at differentiability points of the
test/core field; rough fields are handled by the exact weak equation. -/
theorem actualNormalCoulomb_smooth_product_identity
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r : Fin 4) (f : Fin 4 → Model 4 → ℝ) (hf : ∀ j, DifferentiableAt ℝ (f j) z) :
    (∑ j : Fin 4, ∑ d : Fin 4,
      fderiv ℝ (fun y => actualNormalCoulombCoefficient S s z₀ r j d y * f j y) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d)) =
      (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z₀ r j d z *
        fderiv ℝ (f j) z (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
      actualNormalCoulombDivergenceCorrection S s z₀ r f z := by
  have hp (j d : Fin 4) :
      fderiv ℝ (fun y => actualNormalCoulombCoefficient S s z₀ r j d y * f j y) z
          (EuclideanSpace.basisFun (Fin 4) ℝ d) =
        actualNormalCoulombCoefficient S s z₀ r j d z *
          fderiv ℝ (f j) z (EuclideanSpace.basisFun (Fin 4) ℝ d) +
        actualNormalCoulombCoefficientPartial S s z₀ r j d z * f j z := by
    have ha := ((actualNormalCoulombCoefficient_contDiffOn S hS s z₀ r j d).contDiffAt
      ((S.atlas.charts s).uniformizing_open.mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_fun_mul ha (hf j)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,actualNormalCoulombCoefficientPartial]
    ring
  simp only [hp,Finset.sum_add_distrib,actualNormalCoulombDivergenceCorrection]

#print axioms actualNormalCoulombCoefficientPartial_contDiffOn
#print axioms actualNormalCoulombDivergenceCorrection_locallyL2
#print axioms actualNormalCoulomb_smooth_product_identity
end KnotHolonomy.ContractRevision20261029.ActualNormalCoulombDivergenceCorrection
end
