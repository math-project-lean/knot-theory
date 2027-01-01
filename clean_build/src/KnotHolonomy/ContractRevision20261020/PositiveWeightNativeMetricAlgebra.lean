import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeMetricDerivative

/-!
Finite contraction identities for the literal coordinate metric and literal
Christoffel formula. The auxiliary coordinate expressions below are explicit
finite sums of the original coefficients; they introduce no new geometry.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeSum_three_reorder (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, f a b c) =
      ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, f a b c := by
  calc
    _ = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, f a b c := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

theorem nativeSum_four_reorder (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b c d) =
      ∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ a : Fin n, f a b c d := by
  calc
    _ = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, f a b c d := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, f a b c d := by
      rw [Finset.sum_comm]
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, f a b c d := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, f a b c d := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]

variable (g : SmoothMetric (n := n) M)

def nativeChartMetricBilinear (a : M) (z : Model n) (x y : Model n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, chartMetric g a z i j * x i * y j

def nativeChartChristoffelVector (a : M) (z : Model n) (x y : Model n) : Model n :=
  WithLp.toLp 2 (fun out => ∑ i : Fin n, ∑ j : Fin n,
    christoffel g a z out i j * x i * y j)

def nativeChartMetricDirectional (a : M) (z : Model n) (x y v : Model n) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n,
    fderiv ℝ (fun w => chartMetric g a w j k) z x * y j * v k

theorem nativeChartMetricBilinear_symm (a : M) (z x y : Model n) :
    nativeChartMetricBilinear g a z x y = nativeChartMetricBilinear g a z y x := by
  unfold nativeChartMetricBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [chartMetric_symmetric g a z j i]
  ring

theorem nativeChartMetricBilinear_add_left (a : M) (z x y v : Model n) :
    nativeChartMetricBilinear g a z (x + y) v =
      nativeChartMetricBilinear g a z x v + nativeChartMetricBilinear g a z y v := by
  simp only [nativeChartMetricBilinear, PiLp.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem nativeChartMetricBilinear_add_right (a : M) (z x y v : Model n) :
    nativeChartMetricBilinear g a z x (y + v) =
      nativeChartMetricBilinear g a z x y + nativeChartMetricBilinear g a z x v := by
  simp only [nativeChartMetricBilinear, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Contracting the genuine Christoffel correction with the actual metric
lowers its output index. All three input vectors are shared on both sides. -/
theorem nativeChartChristoffelVector_pairing (a : M) (z x y v : Model n) :
    nativeChartMetricBilinear g a z (nativeChartChristoffelVector g a z x y) v =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (∑ out : Fin n, chartMetric g a z k out * christoffel g a z out i j) *
          x i * y j * v k := by
  calc
    _ = ∑ out : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        chartMetric g a z out k * (christoffel g a z out i j * x i * y j) * v k := by
      simp only [nativeChartMetricBilinear, nativeChartChristoffelVector,
        PiLp.toLp_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ out : Fin n,
        chartMetric g a z out k * (christoffel g a z out i j * x i * y j) * v k :=
      nativeSum_four_reorder _
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro out hout
      rw [chartMetric_symmetric g a z out k]
      ring

theorem nativeChartMetricDirectional_expansion (a : M) (z x y v : Model n) :
    nativeChartMetricDirectional g a z x y v =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        fderiv ℝ (fun w => chartMetric g a w j k) z
          (EuclideanSpace.basisFun (Fin n) ℝ i) * x i * y j * v k := by
  calc
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
        (x i * fderiv ℝ (fun w => chartMetric g a w j k) z
          (EuclideanSpace.basisFun (Fin n) ℝ i)) * y j * v k := by
      unfold nativeChartMetricDirectional
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [nativeModelScalarCLM_apply_eq_sum
        (fderiv ℝ (fun w => chartMetric g a w j k) z) x]
      simp only [Finset.sum_mul]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (x i * fderiv ℝ (fun w => chartMetric g a w j k) z
          (EuclideanSpace.basisFun (Fin n) ℝ i)) * y j * v k :=
      nativeSum_three_reorder _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- The actual pair of Christoffel corrections equals the actual directional
derivative of the metric matrix. This discharges the finite coordinate
algebra needed for intrinsic metric compatibility of the original formula. -/
theorem nativeChartChristoffel_metricCompatibility (a : M) (z x y v : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    nativeChartMetricBilinear g a z (nativeChartChristoffelVector g a z x y) v +
      nativeChartMetricBilinear g a z y (nativeChartChristoffelVector g a z x v) =
        nativeChartMetricDirectional g a z x y v := by
  have hsecond : nativeChartMetricBilinear g a z y
      (nativeChartChristoffelVector g a z x v) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (∑ out : Fin n, chartMetric g a z j out * christoffel g a z out i k) *
          x i * y j * v k := by
    rw [nativeChartMetricBilinear_symm, nativeChartChristoffelVector_pairing]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [nativeChartChristoffelVector_pairing, hsecond, nativeChartMetricDirectional_expansion]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = ((∑ out : Fin n, chartMetric g a z k out * christoffel g a z out i j) +
          (∑ out : Fin n, chartMetric g a z j out * christoffel g a z out i k)) *
          x i * y j * v k := by ring
    _ = _ := by rw [nativeChristoffel_metricCompatibility g a z hz i j k]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
