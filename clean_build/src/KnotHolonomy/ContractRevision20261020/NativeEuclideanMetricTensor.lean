import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The genuine tensor of an original SmoothMetric on a normed model
space, expressed through the canonical tangent identifications. Its
smoothness follows from the original coefficient condition in the actual
identity chart, and its positivity is inherited from that same metric. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeEuclideanMetricTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

def actualEuclideanMetricTensor (b : SmoothMetric (n := n) (Model n)) (x : Model n) :
    Model n →L[ℝ] Model n →L[ℝ] ℝ := by
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ,Model n) x) :=
    inferInstanceAs (NormedAddCommGroup (Model n))
  letI : NormedSpace ℝ (TangentSpace 𝓘(ℝ,Model n) x) :=
    inferInstanceAs (NormedSpace ℝ (Model n))
  exact (b.tensor x).bilinearComp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

theorem actualEuclideanMetricTensor_apply (b : SmoothMetric (n := n) (Model n))
    (x u v : Model n) :
    actualEuclideanMetricTensor b x u v =
      b.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) := rfl

theorem actualEuclideanMetricTensor_coordinates (b : SmoothMetric (n := n) (Model n))
    (x u v : Model n) :
    actualEuclideanMetricTensor b x u v =
      ∑ i : Fin n, ∑ j : Fin n,
        actualEuclideanMetricTensor b x (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) * u i * v j := by
  have hu : (∑ i : Fin n, u i • EuclideanSpace.basisFun (Fin n) ℝ i) = u := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
  have hv : (∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  calc
    _ = actualEuclideanMetricTensor b x
        (∑ i : Fin n, u i • EuclideanSpace.basisFun (Fin n) ℝ i)
        (∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j) := by rw [hu,hv]
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem actualEuclideanMetricTensor_coefficient_contDiff
    (b : SmoothMetric (n := n) (Model n)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x : Model n => actualEuclideanMetricTensor b x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  have h := b.coefficients_smooth (0 : Model n) i j
  apply contDiffOn_univ.mp
  simpa [actualEuclideanMetricTensor, chartFrame, extChartAt_model_space_eq_id,
    mfderiv_id] using h

theorem actualEuclideanMetricTensor_contDiff (b : SmoothMetric (n := n) (Model n)) :
    ContDiff ℝ ∞ (actualEuclideanMetricTensor b) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  have he : (fun x : Model n => actualEuclideanMetricTensor b x u v) =
      (fun x : Model n => ∑ i : Fin n, ∑ j : Fin n,
        actualEuclideanMetricTensor b x (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) * u i * v j) :=
    funext (fun x => actualEuclideanMetricTensor_coordinates b x u v)
  rw [he]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((actualEuclideanMetricTensor_coefficient_contDiff b i j).mul contDiff_const).mul
    contDiff_const

theorem actualEuclideanMetricTensor_positive (b : SmoothMetric (n := n) (Model n))
    (x u : Model n) (hu : u ≠ 0) : 0 < actualEuclideanMetricTensor b x u u := by
  rw [actualEuclideanMetricTensor_apply]
  apply b.positive
  intro hzero
  apply hu
  have h := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) hzero
  simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using h

theorem actualEuclideanMetricTensor_nonneg (b : SmoothMetric (n := n) (Model n))
    (x u : Model n) : 0 ≤ actualEuclideanMetricTensor b x u u := by
  by_cases hu : u = 0
  · subst u
    simp only [map_zero, ContinuousLinearMap.zero_apply, le_refl]
  · exact (actualEuclideanMetricTensor_positive b x u hu).le

#print axioms actualEuclideanMetricTensor_contDiff
#print axioms actualEuclideanMetricTensor_positive

end KnotHolonomy.ContractRevision20261020.NativeEuclideanMetricTensor
