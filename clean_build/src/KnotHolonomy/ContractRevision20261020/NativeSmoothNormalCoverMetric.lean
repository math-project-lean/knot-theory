import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeKoszul

/-! The SAME full-cover metric, now bundled as the original SmoothMetric
on the actual Euclidean covering model. Its Christoffel symbols therefore
belong to the literal original Levi-Civita construction; no independently
chosen connection or replacement metric is introduced. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothNormalCoverMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram

def actualCoverTangentMetricTensor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ := by
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) z) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) z) := inferInstanceAs (NormedSpace ℝ (Model 4))
  exact (actualCoverMetricTensor nu b a z).bilinearComp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap

theorem actualCoverTangentMetricTensor_apply (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) (v w : TangentSpace (𝓡 4) z) :
    actualCoverTangentMetricTensor nu b a z v w = actualCoverMetricTensor nu b a z
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w) := rfl

def actualSmoothNormalCoverMetric (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    SmoothMetric (n := 4) (Model 4) where
  tensor := actualCoverTangentMetricTensor nu b a
  symmetric z v w := actualCoverMetricTensor_symmetric nu b a z _ _
  positive z v hv := actualCoverMetricTensor_positive nu b a z _ (by
    intro hzero
    exact hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
      (hzero.trans (map_zero _).symm)))
  coefficients_smooth q i j := by
    have h : ContDiffOn ℝ ∞ (fun z : Model 4 => actualCoverMetricGram nu b a z i j) univ :=
      (actualCoverMetricGram_coefficient_contDiff nu b a ha i j).contDiffOn
    change ContDiffOn ℝ ∞ (fun z => actualCoverTangentMetricTensor nu b a
      ((extChartAt (𝓡 4) q).symm z) (chartFrame q z i) (chartFrame q z j))
      (extChartAt (𝓡 4) q).target
    simpa [actualCoverTangentMetricTensor_apply,actualCoverMetricGram,chartFrame,
      extChartAt_model_space_eq_id,mfderiv_id] using h

theorem actualSmoothNormalCoverMetric_tensor (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (z : Model 4)
    (v w : TangentSpace (𝓡 4) z) :
    (actualSmoothNormalCoverMetric nu b a ha).tensor z v w =
      actualCoverMetricTensor nu b a z
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w) := rfl

theorem actualSmoothNormalCoverMetric_chartMetric (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (q z : Model 4) :
    chartMetric (actualSmoothNormalCoverMetric nu b a ha) q z = actualCoverMetricGram nu b a z := by
  ext i j
  simp [chartMetric,actualSmoothNormalCoverMetric_tensor,actualCoverMetricGram,
    chartFrame,extChartAt_model_space_eq_id,mfderiv_id]

theorem actualSmoothNormalCoverMetric_christoffel (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (q z : Model 4) (out i j : Fin 4) :
    christoffel (actualSmoothNormalCoverMetric nu b a ha) q z out i j =
      (1/2 : ℝ) * ∑ l : Fin 4, (actualCoverMetricGram nu b a z)⁻¹ out l *
        (fderiv ℝ (fun y => actualCoverMetricGram nu b a y l j) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i) +
         fderiv ℝ (fun y => actualCoverMetricGram nu b a y i l) z
            (EuclideanSpace.basisFun (Fin 4) ℝ j) -
         fderiv ℝ (fun y => actualCoverMetricGram nu b a y i j) z
            (EuclideanSpace.basisFun (Fin 4) ℝ l)) := by
  simp only [christoffel,actualSmoothNormalCoverMetric_chartMetric]

#print axioms actualSmoothNormalCoverMetric
#print axioms actualSmoothNormalCoverMetric_chartMetric
#print axioms actualSmoothNormalCoverMetric_christoffel

end KnotHolonomy.ContractRevision20261020.NativeSmoothNormalCoverMetric
