import KnotHolonomy.ContractRevision20261020.NativeAllTensorIntrinsicNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The intrinsic Hilbert--Schmidt norm of a real covariant tensor, in the
original metric. Its scalar continuity follows in fixed actual charts
from the literal inverse metric; no continuity or measurability of the
preferred orthonormal frame selector is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.NativeRealTensorMetricNorm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M) {p : ℕ}

def realTensorMetricNormSq
    (T : ∀ q : M, ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) ℝ)
    (q : M) : ℝ :=
  ∑ index : Fin p → Fin n, ‖T q (fun j => metricFrame g q (index j))‖ ^ 2

def realTensorMetricNorm
    (T : ∀ q : M, ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) ℝ)
    (q : M) : ℝ := Real.sqrt (realTensorMetricNormSq g T q)

theorem realTensorMetricNormSq_nonneg
    (T : ∀ q : M, ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) ℝ)
    (q : M) : 0 ≤ realTensorMetricNormSq g T q :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem realTensorMetricNormSq_fixedChart
    (T : ∀ q : M, ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) ℝ)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    realTensorMetricNormSq g T ((extChartAt (𝓡 n) a).symm z) =
      ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) *
          ⟪T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (i j)),
            T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (k j))⟫_ℝ := by
  simpa only [realTensorMetricNormSq, real_inner_self_eq_norm_sq,
    actualFixedChartTangentBasis_gram, actualFixedChartTangentBasis_apply] using
    actualMetricFrame_tensor_pairing_in_basis g ((extChartAt (𝓡 n) a).symm z)
      (actualFixedChartTangentBasis a z hz) (T ((extChartAt (𝓡 n) a).symm z))
      (T ((extChartAt (𝓡 n) a).symm z))

/-- Fixed-chart continuity proves continuity of the intrinsic scalar at
the original point, on any actual common-chart neighborhood. -/
theorem realTensorMetricNorm_continuousAt
    (T : ∀ q : M, ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) ℝ)
    (a : M) (U : Set (Model n))
    (hU : U ∈ 𝓝 (extChartAt (𝓡 n) a a))
    (hsub : U ⊆ (extChartAt (𝓡 n) a).target)
    (hT : ∀ index : Fin p → Fin n, ContinuousOn
      (fun z => T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (index j))) U) :
    ContinuousAt (realTensorMetricNorm g T) a := by
  let e := extChartAt (𝓡 n) a
  let f := realTensorMetricNormSq g T
  let H : Model n → ℝ := fun z =>
    ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
      (∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) *
        ⟪T (e.symm z) (fun j => chartFrame a z (i j)),
          T (e.symm z) (fun j => chartFrame a z (k j))⟫_ℝ
  have hH : ContinuousOn H U := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro k _
    have hG : ContinuousOn (fun z => ∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) U := by
      apply continuousOn_finsetProd
      intro j _
      exact (nativeInverseChartMetricCoefficient_contDiffOn g a (i j) (k j)).continuousOn.mono hsub
    exact hG.mul ((hT i).inner (hT k))
  have heq : EqOn (fun z => f (e.symm z)) H U := by
    intro z hz
    exact realTensorMetricNormSq_fixedChart g T a z (hsub hz)
  have hloc : ContinuousOn (fun z => f (e.symm z)) U :=
    (continuousOn_congr heq).mpr hH
  have hc : ContinuousAt (fun x => f (e.symm (e x))) a :=
    (hloc.continuousAt hU).comp (continuousAt_extChartAt (I := 𝓡 n) a)
  have hf : ContinuousAt f a := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) a] with x hx
    exact congrArg f (e.left_inv hx).symm
  exact Real.continuous_sqrt.continuousAt.comp hf

theorem realTensorMetricNorm_le_of_coeff_bound
    (T : ∀ q : M, ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) ℝ)
    (q : M) (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ index : Fin p → Fin n, ‖T q (fun j => metricFrame g q (index j))‖ ≤ B) :
    realTensorMetricNorm g T q ≤ Real.sqrt (Fintype.card (Fin p → Fin n) : ℝ) * B := by
  have hsum : realTensorMetricNormSq g T q ≤
      (Fintype.card (Fin p → Fin n) : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _index : Fin p → Fin n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro index _
        exact pow_le_pow_left₀ (norm_nonneg _) (hT index) 2
      _ = _ := by simp
  apply (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hB)).mpr
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hsum

#print axioms realTensorMetricNorm_continuousAt
#print axioms realTensorMetricNorm_le_of_coeff_bound
end KnotHolonomy.ContractRevision20261029.NativeRealTensorMetricNorm
end
