import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeMetricDerivative

/-!
The derivative of the literal original inverse chart metric. Every scalar
coefficient is differentiated in the same fixed original chart. Invertibility
comes from the actual positive metric, and the derivative is obtained from
the differentiated inverse identity, without changing the matrix topology.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)

/-- Differentiating the SAME actual inverse-metric identity in a fixed
coordinate direction. This is a genuine scalar coefficient derivative. -/
theorem nativeInverseChartMetric_derivative_product (a : M) (z ξ : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j : Fin n) :
    (∑ k : Fin n, (fderiv ℝ (fun w => chartMetric g a w i k) z ξ) *
      (chartMetric g a z)⁻¹ k j) +
      (∑ k : Fin n, chartMetric g a z i k *
        fderiv ℝ (fun w => (chartMetric g a w)⁻¹ k j) z ξ) = 0 := by
  have hg (r s : Fin n) : DifferentiableAt ℝ (fun w => chartMetric g a w r s) z :=
    ((g.coefficients_smooth a r s).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hh (r s : Fin n) : DifferentiableAt ℝ (fun w => (chartMetric g a w)⁻¹ r s) z :=
    ((nativeInverseChartMetricCoefficient_contDiffOn g a r s).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have ht (k : Fin n) : DifferentiableAt ℝ
      (fun w => chartMetric g a w i k * (chartMetric g a w)⁻¹ k j) z :=
    (hg i k).mul (hh k j)
  have he : (fun w => ∑ k : Fin n, chartMetric g a w i k * (chartMetric g a w)⁻¹ k j)
      =ᶠ[𝓝 z] (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with w hw
    have hu : IsUnit (chartMetric g a w).det :=
      isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g a w hw).ne'
    exact congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j)
      (Matrix.mul_nonsing_inv (chartMetric g a w) hu)
  calc
    _ = fderiv ℝ
        (fun w => ∑ k : Fin n, chartMetric g a w i k * (chartMetric g a w)⁻¹ k j) z ξ := by
      rw [fderiv_fun_sum (u := Finset.univ) (fun k _ => ht k),
        ContinuousLinearMap.sum_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [fderiv_fun_mul (hg i k) (hh k j)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    _ = 0 := by rw [he.fderiv_eq]; simp

/-- Exact inverse-metric compatibility in the original chart:
partial H = - Gamma H - H Gamma-transpose. The same literal Christoffel
coefficients occur in the original native tensor correction. -/
theorem nativeInverseChartMetric_coordinate_derivative (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (direction i j : Fin n) :
    fderiv ℝ (fun w => (chartMetric g a w)⁻¹ i j) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction) =
      -(∑ k : Fin n, christoffel g a z i direction k * (chartMetric g a z)⁻¹ k j) -
        ∑ k : Fin n, (chartMetric g a z)⁻¹ i k * christoffel g a z j direction k := by
  let B : Matrix (Fin n) (Fin n) ℝ := chartMetric g a z
  let H : Matrix (Fin n) (Fin n) ℝ := B⁻¹
  let C : Matrix (Fin n) (Fin n) ℝ := fun r s => christoffel g a z r direction s
  let A : Matrix (Fin n) (Fin n) ℝ := fun r s =>
    fderiv ℝ (fun w => chartMetric g a w r s) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction)
  let D : Matrix (Fin n) (Fin n) ℝ := fun r s =>
    fderiv ℝ (fun w => (chartMetric g a w)⁻¹ r s) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction)
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g a z hz).ne'
  have hBH : B * H = 1 := Matrix.mul_nonsing_inv B hu
  have hHB : H * B = 1 := Matrix.nonsing_inv_mul B hu
  have hprod : A * H + B * D = 0 := by
    ext r s
    exact nativeInverseChartMetric_derivative_product g a z
      (EuclideanSpace.basisFun (Fin n) ℝ direction) hz r s
  have hA : A = Cᵀ * B + B * C := by
    ext r s
    change fderiv ℝ (fun w => chartMetric g a w r s) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction) = _
    rw [← nativeChristoffel_metricCompatibility g a z hz direction r s]
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,B,C]
    refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
    · apply Finset.sum_congr rfl
      intro k _
      rw [chartMetric_symmetric g a z k s]
      ring
    · rfl
  have hzero : H * A * H + D = 0 := by
    calc
      _ = H * (A * H + B * D) := by
        rw [Matrix.mul_add,← Matrix.mul_assoc H B D,hHB,Matrix.one_mul]
        rw [Matrix.mul_assoc]
      _ = 0 := by rw [hprod,Matrix.mul_zero]
  have hD : D = -(H * A * H) := by
    calc
      D = (H * A * H + D) - H * A * H := by abel
      _ = -(H * A * H) := by rw [hzero,zero_sub]
  have hcontract : H * (Cᵀ * B + B * C) * H = H * Cᵀ + C * H := by
    rw [Matrix.mul_add,Matrix.add_mul]
    congr 1
    · calc
        H * (Cᵀ * B) * H = H * Cᵀ * (B * H) := by simp only [Matrix.mul_assoc]
        _ = H * Cᵀ := by rw [hBH,Matrix.mul_one]
    · calc
        H * (B * C) * H = (H * B) * (C * H) := by simp only [Matrix.mul_assoc]
        _ = C * H := by rw [hHB,Matrix.one_mul]
  rw [hA,hcontract] at hD
  have hentry := congrArg (fun R : Matrix (Fin n) (Fin n) ℝ => R i j) hD
  change D i j = _
  rw [hentry]
  simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,H,B,C]
  ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
