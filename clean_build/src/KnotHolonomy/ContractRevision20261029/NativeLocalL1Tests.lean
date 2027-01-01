import KnotHolonomy.ContractRevision20261029.NativeStrongLpAlgebra
import KnotHolonomy.ContractRevision20261029.NativeLocalSmoothL4Convergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual compact test pairings pass to the same strong local L1 limit.
Only continuity of the fixed test on its compact support is needed. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261029.NativeLocalL1Tests
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261029.NativeStrongLpAlgebra
open KnotHolonomy.ContractRevision20261029.NativeLocalSmoothL4Convergence

theorem local_L1_testPairing_tendsto {n : ℕ}
    (C : Set (Model n)) (hC : IsCompact C)
    (f : ℕ → Model n → ℝ) (g test : Model n → ℝ)
    (hf : LpConvergence (volume.restrict C) 1 f g)
    (htest : ContinuousOn test C) (hsupport : ∀ z, z ∉ C → test z = 0) :
    Tendsto (fun N => ∫ z, f N z*test z) atTop (𝓝 (∫ z, g z*test z)) := by
  have htm : MemLp test ∞ (volume.restrict C) := continuousOn_compact_memLp C hC ∞ test htest
  have hp := LpConvergence.bilinear (r := 1) (ContinuousLinearMap.mul ℝ ℝ)
    hf (LpConvergence.const test htm)
  have hi := tendsto_integral_of_L1' (μ := volume.restrict C) (fun z => g z*test z)
    (Eventually.of_forall (fun N => memLp_one_iff_integrable.mp (hp.seq_memLp N))) hp.norm_tendsto
  change Tendsto (fun N => ∫ z in C, f N z*test z) atTop (𝓝 (∫ z in C, g z*test z)) at hi
  have heq (a : Model n → ℝ) : (∫ z in C, a z*test z) = ∫ z, a z*test z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hsupport z hz, mul_zero])
  simpa only [heq] using hi

theorem local_L1_testPairing_integrable {n : ℕ}
    (C : Set (Model n)) (hC : IsCompact C) (g test : Model n → ℝ)
    (hg : MemLp g 1 (volume.restrict C))
    (htest : ContinuousOn test C) (hsupport : ∀ z, z ∉ C → test z = 0) :
    Integrable (fun z => g z*test z) := by
  have htm : MemLp test ∞ (volume.restrict C) := continuousOn_compact_memLp C hC ∞ test htest
  have hp := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hg htm
  have hi : IntegrableOn (fun z => g z*test z) C volume := memLp_one_iff_integrable.mp hp
  apply hi.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [hsupport z hz, mul_zero]

#print axioms local_L1_testPairing_tendsto
end KnotHolonomy.ContractRevision20261029.NativeLocalL1Tests
