import KnotHolonomy.ProofExecution20261113.LocalMetricFrame
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module NormedSpace
open scoped BigOperators Topology ContDiff Manifold Matrix InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofExecution20261113.LocalMetricFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts

universe u

open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.LocalTangentCalculus

private theorem change_entry_le_one
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M) (a q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (i j : Fin n) :
    |g.tensor q (metricFrame g q i) (frameField g a j q)| ≤ 1 := by
  let e := PhysicalTangent.toNative g q
  have hi : ‖e.symm (metricFrame g q i)‖ = 1 := by
    have he : originalMetricONB g q i = e.symm (metricFrame g q i) :=
      congrFun (originalMetricONB_full_value g q) i
    exact (congrArg norm he).symm.trans ((originalMetricONB g q).orthonormal.1 i)
  have hj : ‖e.symm (frameField g a j q)‖ = 1 := by
    have hs : ‖e.symm (frameField g a j q)‖ ^ 2 = 1 := by
      rw [PhysicalTangent.norm_sq_eq_g]
      change g.tensor q (frameField g a j q) (frameField g a j q) = 1
      rw [frameField_pair g a q hq j j, ite_eq_left rfl]
    nlinarith [norm_nonneg (e.symm (frameField g a j q))]
  have h := abs_real_inner_le_norm (e.symm (metricFrame g q i))
    (e.symm (frameField g a j q))
  rw [hi, hj, one_mul] at h
  exact h

theorem smooth_scalar_first_derivatives_are_bounded_in_every_actual_metric_frame_on_compacts :
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
      [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)
      (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f →
      ∀ A : Set M, IsCompact A →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ A, ∀ i : Fin n, |mvfderiv (𝓡 n) f q (metricFrame g q i)| ≤ B := by
  intro n M _ _ _ g f hf A hA
  refine hA.induction_on (p := fun S => ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ S, ∀ i : Fin n,
    |mvfderiv (𝓡 n) f q (metricFrame g q i)| ≤ B) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun q hq => (Set.notMem_empty q hq).elim⟩
  · rintro S T hST ⟨B, hB, hb⟩
    exact ⟨B, hB, fun q hq => hb q (hST hq)⟩
  · rintro S T ⟨B, hB, hb⟩ ⟨C, hC, hc⟩
    refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
    intro q hq i
    rcases hq with h | h
    · exact (hb q h i).trans (le_max_left _ _)
    · exact (hc q h i).trans (le_max_right _ _)
  · intro a _
    let U := (extChartAt (𝓡 n) a).source
    have ho : IsOpen U := isOpen_extChartAt_source a
    have ha : U ∈ 𝓝 a := ho.mem_nhds (mem_extChartAt_source a)
    let L : M → ℝ := fun q => ∑ j : Fin n, |mvfderiv (𝓡 n) f q (frameField g a j q)|
    have hL : ContinuousOn L U := by
      unfold L
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact (local_mvfderiv_apply_contMDiffOn U ho f hf.contMDiffOn
        (frameField g a j) (frameField_contMDiffOn g a j)).continuousOn.abs
    have hlt : ∀ᶠ q in 𝓝 a, L q < L a + 1 :=
      (hL.continuousAt ha).eventually (gt_mem_nhds (lt_add_one (L a)))
    refine ⟨U ∩ {q | L q < L a + 1}, mem_nhdsWithin_of_mem_nhds
      (inter_mem ha hlt), max 0 (L a + 1), le_max_left _ _, ?_⟩
    intro q hq i
    have hqU : q ∈ U := hq.1
    have hqL : L q < L a + 1 := hq.2
    refine le_trans ?_ (hqL.le.trans (le_max_right _ _))
    rw [frameField_expansion g a q hqU (metricFrame g q i), map_sum]
    unfold L
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_smul, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (change_entry_le_one g a q hqU i j)

end KnotHolonomy.ProofExecution20261113.OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts
