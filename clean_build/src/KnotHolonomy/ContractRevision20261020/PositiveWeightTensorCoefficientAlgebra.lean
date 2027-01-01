import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricBases

/-! Exact algebra for the original metric coefficient array and the literal
fixed-chart tensor coefficient. Fixed-chart equalities are restricted to the
original chart domain; no property of a partial chart off its source is used. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem actualMetricFiberCoefficient_add (q : M) (v w : V q) (i : Fin r) :
    metricFiberCoefficient F b q (v+w) i =
      metricFiberCoefficient F b q v i + metricFiberCoefficient F b q w i :=
  congrFun ((actualMetricFiberEquiv F b q).map_add v w) i

theorem actualMetricFiberCoefficient_sub (q : M) (v w : V q) (i : Fin r) :
    metricFiberCoefficient F b q (v-w) i =
      metricFiberCoefficient F b q v i - metricFiberCoefficient F b q w i :=
  congrFun ((actualMetricFiberEquiv F b q).map_sub v w) i

theorem actualMetricFiberCoefficient_smul (q : M) (t : ℝ) (v : V q) (i : Fin r) :
    metricFiberCoefficient F b q (t • v) i = t * metricFiberCoefficient F b q v i := by
  exact congrFun ((actualMetricFiberEquiv F b q).map_smul t v) i

theorem actualMetricFiberCoefficient_zero (q : M) (i : Fin r) :
    metricFiberCoefficient F (V := V) b q 0 i = 0 :=
  congrFun (map_zero (actualMetricFiberEquiv F (V := V) b q)) i

variable (g : SmoothMetric (n := n) M) (weight : M → ℝ)

theorem actualWeightedTensor_add {p : ℕ} (a c : Tensor (n := n) (V := V) p) :
    CovariantWeakSobolev.weightedTensor F g b weight (a+c) =
      CovariantWeakSobolev.weightedTensor F g b weight a +
        CovariantWeakSobolev.weightedTensor F g b weight c := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient F b q
      (a q (fun j => metricFrame g q (index.1 j)) +
        c q (fun j => metricFrame g q (index.1 j))) index.2 = _
  rw [actualMetricFiberCoefficient_add, mul_add]
  rfl

theorem actualWeightedTensor_sub {p : ℕ} (a c : Tensor (n := n) (V := V) p) :
    CovariantWeakSobolev.weightedTensor F g b weight (a-c) =
      CovariantWeakSobolev.weightedTensor F g b weight a -
        CovariantWeakSobolev.weightedTensor F g b weight c := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient F b q
      (a q (fun j => metricFrame g q (index.1 j)) -
        c q (fun j => metricFrame g q (index.1 j))) index.2 = _
  rw [actualMetricFiberCoefficient_sub, mul_sub]
  rfl

theorem actualWeightedTensor_smul {p : ℕ} (t : ℝ) (a : Tensor (n := n) (V := V) p) :
    CovariantWeakSobolev.weightedTensor F g b weight (t • a) =
      t • CovariantWeakSobolev.weightedTensor F g b weight a := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient F b q
      (t • a q (fun j => metricFrame g q (index.1 j))) index.2 =
        t * (weight q * metricFiberCoefficient F b q
          (a q (fun j => metricFrame g q (index.1 j))) index.2)
  rw [actualMetricFiberCoefficient_smul]
  ring

theorem actualWeightedTensor_zero (p : ℕ) :
    CovariantWeakSobolev.weightedTensor F g b weight
      (0 : Tensor (n := n) (V := V) p) = 0 := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient F b q 0 index.2 = 0
  rw [actualMetricFiberCoefficient_zero, mul_zero]

theorem actualTensorCoefficient_add (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    {p : ℕ} (a c : Tensor (n := n) (V := V) p)
    (index : Fin p → Fin n) (out : Fin r) :
    CovariantWeakSobolev.tensorCoefficient F b (a+c) q index out z =
      CovariantWeakSobolev.tensorCoefficient F b a q index out z +
        CovariantWeakSobolev.tensorCoefficient F b c q index out z := by
  change b.repr ((trivializationAt F V q).continuousLinearEquivAt ℝ
      ((extChartAt (𝓡 n) q).symm z) hz.2
      (a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)) +
        c ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)))) out = _
  rw [map_add, map_add]
  rfl

theorem actualTensorCoefficient_sub (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    {p : ℕ} (a c : Tensor (n := n) (V := V) p)
    (index : Fin p → Fin n) (out : Fin r) :
    CovariantWeakSobolev.tensorCoefficient F b (a-c) q index out z =
      CovariantWeakSobolev.tensorCoefficient F b a q index out z -
        CovariantWeakSobolev.tensorCoefficient F b c q index out z := by
  change b.repr ((trivializationAt F V q).continuousLinearEquivAt ℝ
      ((extChartAt (𝓡 n) q).symm z) hz.2
      (a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)) -
        c ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)))) out = _
  rw [map_sub, map_sub]
  rfl

theorem actualTensorCoefficient_smul (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    {p : ℕ} (t : ℝ) (a : Tensor (n := n) (V := V) p)
    (index : Fin p → Fin n) (out : Fin r) :
    CovariantWeakSobolev.tensorCoefficient F b (t • a) q index out z =
      t * CovariantWeakSobolev.tensorCoefficient F b a q index out z := by
  change b.repr ((trivializationAt F V q).continuousLinearEquivAt ℝ
      ((extChartAt (𝓡 n) q).symm z) hz.2
      (t • a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)))) out = _
  rw [map_smul, map_smul]
  rfl

theorem actualTensorCoefficient_zero (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    (p : ℕ) (index : Fin p → Fin n) (out : Fin r) :
    CovariantWeakSobolev.tensorCoefficient F b (0 : Tensor (n := n) (V := V) p)
      q index out z = 0 := by
  change b.repr ((trivializationAt F V q).continuousLinearEquivAt ℝ
      ((extChartAt (𝓡 n) q).symm z) hz.2 0) out = 0
  rw [map_zero, map_zero]
  rfl

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
