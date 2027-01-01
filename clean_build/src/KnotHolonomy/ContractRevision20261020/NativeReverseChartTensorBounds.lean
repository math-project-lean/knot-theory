import KnotHolonomy.ContractRevision20261020.NativeChartFrameBounds
import KnotHolonomy.ContractRevision20261020.PositiveWeightFixedChartBounds

/-! Reverse compact estimates for the literal original weighted tensor.
The original metric frame may depend on a preferred chart. Its coefficients
are bounded by the already verified fixed-chart metric estimate; no
regularity of that selector is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem actualWeightedTensor_norm_le_frame_sum {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q‖ ≤
      ∑ index : Fin p → Fin n, ‖a q (fun j => metricFrame g q (index j))‖ := by
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun index : Fin p → Fin n =>
      ‖a q (fun j => metricFrame g q (index j))‖) (fun i _ => norm_nonneg _)
  rw [← actualWeightedTensor_norm_sq F g b a q] at hs
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (f := fun index : Fin p → Fin n => ‖a q (fun j => metricFrame g q (index j))‖)
    (fun i _ => norm_nonneg _)
  nlinarith [norm_nonneg (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q)]

theorem actualTensor_metricFrame_fixedChart_expansion {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) (index : Fin p → Fin n) :
    a ((extChartAt (𝓡 n) q).symm z)
      (fun j => metricFrame g ((extChartAt (𝓡 n) q).symm z) (index j)) =
    ∑ indices : Fin p → Fin n,
      (∏ j : Fin p, chartVector q (fun x => metricFrame g x (index j)) z (indices j)) •
        a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (indices j)) := by
  calc
    _ = a ((extChartAt (𝓡 n) q).symm z) (fun j => ∑ i : Fin n,
        chartVector q (fun x => metricFrame g x (index j)) z i • chartFrame q z i) := by
      congr 1
      funext j
      exact vector_eq_chartFrame_sum q (fun x => metricFrame g x (index j)) z hz
    _ = _ := by
      change (a ((extChartAt (𝓡 n) q).symm z)).toMultilinearMap _ = _
      rw [MultilinearMap.map_sum]
      simp only [MultilinearMap.map_smul_univ, ContinuousMultilinearMap.coe_coe]

theorem actualTensor_chartFrame_norm_le_coefficient_sum {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    (hIso : ∀ v : V ((extChartAt (𝓡 n) q).symm z),
      ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2 v‖ = ‖v‖)
    (index : Fin p → Fin n) :
    ‖a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j))‖ ≤
      (∑ out : Fin r, ‖b out‖) *
        ∑ out : Fin r, |CovariantWeakSobolev.tensorCoefficient F b a q index out z| := by
  let w := (trivializationAt F V q).continuousLinearEquivAt ℝ
    ((extChartAt (𝓡 n) q).symm z) hz.2
    (a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)))
  have heq (out : Fin r) : b.repr w out =
      CovariantWeakSobolev.tensorCoefficient F b a q index out z := rfl
  calc
    _ = ‖w‖ := (hIso _).symm
    _ = ‖∑ out : Fin r, b.repr w out • b out‖ := congrArg norm (b.sum_repr w).symm
    _ ≤ ∑ out : Fin r, ‖b.repr w out • b out‖ := norm_sum_le _ _
    _ = ∑ out : Fin r,
        |CovariantWeakSobolev.tensorCoefficient F b a q index out z| * ‖b out‖ := by
      simp only [norm_smul, Real.norm_eq_abs, heq]
    _ ≤ ∑ out : Fin r,
        |CovariantWeakSobolev.tensorCoefficient F b a q index out z| *
          (∑ k : Fin r, ‖b k‖) := by
      apply Finset.sum_le_sum
      intro out hout
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k : Fin r => ‖b k‖)
          (fun k _ => norm_nonneg _) (Finset.mem_univ out)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem actualWeightedTensor_norm_le_fixedChart_coefficients {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    (hIso : ∀ v : V ((extChartAt (𝓡 n) q).symm z),
      ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2 v‖ = ‖v‖)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i j : Fin n, |chartVector q (fun x => metricFrame g x j) z i| ≤ B) :
    ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
      ((extChartAt (𝓡 n) q).symm z)‖ ≤
    ((Fintype.card (Fin p → Fin n) : ℝ) * (B^p * ∑ out : Fin r, ‖b out‖)) *
      ∑ indices : Fin p → Fin n, ∑ out : Fin r,
        |CovariantWeakSobolev.tensorCoefficient F b a q indices out z| := by
  have hpow (index indices : Fin p → Fin n) :
      |∏ j : Fin p, chartVector q (fun x => metricFrame g x (index j)) z (indices j)| ≤ B^p := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _j : Fin p, B := Finset.prod_le_prod₀
        (fun j _ => abs_nonneg _) (fun j _ => hbound (indices j) (index j))
      _ = _ := by simp
  have hframe (index : Fin p → Fin n) :
      ‖a ((extChartAt (𝓡 n) q).symm z)
        (fun j => metricFrame g ((extChartAt (𝓡 n) q).symm z) (index j))‖ ≤
      (B^p * ∑ out : Fin r, ‖b out‖) *
        ∑ indices : Fin p → Fin n, ∑ out : Fin r,
          |CovariantWeakSobolev.tensorCoefficient F b a q indices out z| := by
    rw [actualTensor_metricFrame_fixedChart_expansion g a q z hz.1 index]
    calc
      _ ≤ ∑ indices : Fin p → Fin n,
          ‖(∏ j : Fin p, chartVector q (fun x => metricFrame g x (index j)) z (indices j)) •
            a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (indices j))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ indices : Fin p → Fin n,
          B^p * ((∑ out : Fin r, ‖b out‖) *
            ∑ out : Fin r, |CovariantWeakSobolev.tensorCoefficient F b a q indices out z|) := by
        apply Finset.sum_le_sum
        intro indices hi
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hpow index indices)
          (actualTensor_chartFrame_norm_le_coefficient_sum F b a q z hz hIso indices)
          (norm_nonneg _) (pow_nonneg hB _)
      _ = _ := by simp only [← mul_assoc, Finset.mul_sum]
  calc
    _ ≤ ∑ index : Fin p → Fin n,
        ‖a ((extChartAt (𝓡 n) q).symm z)
          (fun j => metricFrame g ((extChartAt (𝓡 n) q).symm z) (index j))‖ :=
      actualWeightedTensor_norm_le_frame_sum F g b a _
    _ ≤ ∑ _index : Fin p → Fin n,
        (B^p * ∑ out : Fin r, ‖b out‖) *
          ∑ indices : Fin p → Fin n, ∑ out : Fin r,
            |CovariantWeakSobolev.tensorCoefficient F b a q indices out z| :=
      Finset.sum_le_sum (fun index _ => hframe index)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- One constant controls the original weighted norm by all literal fixed
chart coefficients on a compact set. It is independent of the tensor. -/
theorem actualWeightedTensor_compact_reverse_bound (q : M) (p : ℕ)
    (C : Set (Model n)) (hC : IsCompact C)
    (hsub : C ⊆ CovariantWeakSobolev.chartDomain F (V := V) q)
    (hIso : ∀ z (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
      (v : V ((extChartAt (𝓡 n) q).symm z)),
      ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2 v‖ = ‖v‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ a : Tensor (n := n) (V := V) p,
      ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
        ((extChartAt (𝓡 n) q).symm z)‖ ≤
      B * ∑ indices : Fin p → Fin n, ∑ out : Fin r,
        |CovariantWeakSobolev.tensorCoefficient F b a q indices out z| := by
  obtain ⟨B, hB, hb⟩ := actualMetricFrame_chartVector_compact_bound g q C hC
    (fun z hz => (hsub hz).1)
  refine ⟨(Fintype.card (Fin p → Fin n) : ℝ) * (B^p * ∑ out : Fin r, ‖b out‖),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hB _)
      (Finset.sum_nonneg (fun out _ => norm_nonneg _))), ?_⟩
  intro z hz a
  exact actualWeightedTensor_norm_le_fixedChart_coefficients F g b a q z (hsub hz)
    (hIso z (hsub hz)) B hB (hb z hz)

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
