import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeviCivitaRegularity
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorEvaluationBounds

/-! Uniform bounds for the ORIGINAL metric frame in any fixed original
chart. The bound is a continuous function of that chart's actual metric
and inverse metric. No continuity or measurability is assumed for the
preferred-frame selector itself. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)

/-- Pairing against an ORIGINAL orthonormal metric-frame vector extracts
the coordinate in the SAME actual metric basis. -/
theorem actualMetricFrame_pairing_eq_repr (q : M)
    (v : TangentSpace (𝓡 n) q) (i : Fin n) :
    g.tensor q (metricFrame g q i) v = (actualMetricBasis g q).repr v i := by
  have hv : v = ∑ j : Fin n, (actualMetricBasis g q).repr v j • metricFrame g q j := by
    simpa only [actualMetricBasis_apply] using ((actualMetricBasis g q).sum_repr v).symm
  have hG (j : Fin n) :
      g.tensor q (metricFrame g q i) (metricFrame g q j) = if i = j then 1 else 0 :=
    actualMetricFrameIdentityGoal g q i j
  calc
    _ = g.tensor q (metricFrame g q i)
        (∑ j : Fin n, (actualMetricBasis g q).repr v j • metricFrame g q j) :=
      congrArg (g.tensor q (metricFrame g q i)) hv
    _ = ∑ j : Fin n, (actualMetricBasis g q).repr v j *
        g.tensor q (metricFrame g q i) (metricFrame g q j) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by simp [hG]

/-- This explicit finite expression uses only the ORIGINAL fixed-chart
metric coefficients, so its compact upper bounds are genuine. -/
def actualChartInverseFrameFactor (a : M) (z : Model n) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin n,
    |(chartMetric g a z)⁻¹ i k| * Real.sqrt (chartMetric g a z k k)

theorem actualChartInverseFrameFactor_nonneg (a : M) (z : Model n) :
    0 ≤ actualChartInverseFrameFactor g a z := by
  unfold actualChartInverseFrameFactor
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun k _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))

theorem actualChartInverseFrameFactor_continuousOn (a : M) :
    ContinuousOn (actualChartInverseFrameFactor g a) (extChartAt (𝓡 n) a).target := by
  apply continuousOn_finsetSum
  intro i hi
  apply continuousOn_finsetSum
  intro k hk
  exact (nativeInverseChartMetricCoefficient_contDiffOn g a i k).continuousOn.abs.mul
    (g.coefficients_smooth a k k).continuousOn.sqrt

/-- Every component of every ORIGINAL metric-frame vector is bounded by
the same fixed-chart factor, even if its preferred chart changes. -/
theorem actualMetricFrame_chartVector_abs_le (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j : Fin n) :
    |chartVector a (fun q => metricFrame g q j) z i| ≤
      actualChartInverseFrameFactor g a z := by
  have hpair (k : Fin n) :
      |g.tensor ((extChartAt (𝓡 n) a).symm z)
        (metricFrame g ((extChartAt (𝓡 n) a).symm z) j)
        (nativeFixedChartField a k ((extChartAt (𝓡 n) a).symm z))| ≤
        Real.sqrt (chartMetric g a z k k) := by
    rw [nativeFixedChartField_on_chart a z hz k,
      actualMetricFrame_pairing_eq_repr]
    exact actualMetricBasis_repr_abs_le g ((extChartAt (𝓡 n) a).symm z)
      (chartFrame a z k) j
  rw [nativeVector_fixedChart_metric_recovery g a (fun q => metricFrame g q j) z hz i]
  calc
    _ ≤ ∑ k : Fin n,
        |(chartMetric g a z)⁻¹ i k *
          g.tensor ((extChartAt (𝓡 n) a).symm z)
            (metricFrame g ((extChartAt (𝓡 n) a).symm z) j)
            (nativeFixedChartField a k ((extChartAt (𝓡 n) a).symm z))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n,
        |(chartMetric g a z)⁻¹ i k| * Real.sqrt (chartMetric g a z k k) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpair k) (abs_nonneg _)
    _ ≤ actualChartInverseFrameFactor g a z := by
      exact Finset.single_le_sum (f := fun l : Fin n => ∑ k : Fin n,
        |(chartMetric g a z)⁻¹ l k| * Real.sqrt (chartMetric g a z k k))
        (fun l _ => Finset.sum_nonneg (fun k _ =>
          mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) (Finset.mem_univ i)

/-- One actual finite bound works for all metric-frame vectors and all
coordinates throughout the chosen compact original chart subset. -/
theorem actualMetricFrame_chartVector_compact_bound (a : M) (C : Set (Model n))
    (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 n) a).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ i j : Fin n,
      |chartVector a (fun q => metricFrame g q j) z i| ≤ B := by
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
    ((actualChartInverseFrameFactor_continuousOn g a).mono hsub)
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  intro z hz i j
  apply (actualMetricFrame_chartVector_abs_le g a z (hsub hz) i j).trans
  exact (le_abs_self _).trans ((hR z hz).trans (le_max_right _ _))

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
