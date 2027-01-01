import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03CutoffSlotReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06JetOrderEnergy
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeMollifierApproximation

theorem mollified_tensor_energy_integrable (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) :
    Integrable (tensorJetEnergy d r n (smoothTest d r ε hε (J.slot (zeroJetIndex d m)))) volume := by
  have h := integrable_finset_sum Finset.univ (fun (a : Fin n → Fin d) _ =>
    (smoothTest_memLp d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩)).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0))
  have he : (fun x => ∑ a : Fin n → Fin d,
      ‖smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) x‖^2) =
      tensorJetEnergy d r n (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) := by
    funext x
    exact smoothTest_orderedEnergy_readback d r m ε hε J n hn x
  exact he ▸ h

theorem mollified_tensor_sq_integrable (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n
      (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) x‖^2) volume := by
  have hc := (smoothTest_contDiff d r ε hε (J.slot (zeroJetIndex d m))
    ((Lp.memLp (J.slot (zeroJetIndex d m))).locallyIntegrable (by norm_num))).continuous_iteratedFDeriv (m := n) (by simp)
  apply ((mollified_tensor_energy_integrable d r m ε hε J n hn).const_mul
    (tensorDecodingConstant d r n)).mono' (hc.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact tensorOperator_le_coordinateEnergy d r n _)

/-- The SAME constructed cutoff has a radius-independent bound at each
requested finite order once R >= 1, obtained from its literal R^-j law. -/
theorem scaledCoreCutoff_uniform_finite_bounds (d N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀R : ℝ, 1 ≤ R → ∀n ≤ N, ∀x : NativeE d,
      ‖iteratedFDeriv ℝ n (scaledCoreCutoff d R) x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := scaledCoreCutoff_finite_bounds d N
  refine ⟨C,hC,?_⟩
  intro R hR n hn x
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hi : R⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hR
  have hp : (R⁻¹)^n ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hpos.le) hi
  exact (hb R hpos n hn x).trans (by nlinarith)

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollified_tensor_energy_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollified_tensor_sq_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.scaledCoreCutoff_uniform_finite_bounds
