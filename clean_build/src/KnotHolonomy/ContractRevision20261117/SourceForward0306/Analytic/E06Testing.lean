import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06WeakJets
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem test_memLp (d r : ℕ) (φ : compactTests d r) : MemLp φ.val 2 volume :=
  φ.property.1.continuous.memLp_of_hasCompactSupport (compactTest_hasCompactSupport d r φ)

def testToL2 (d r : ℕ) : compactTests d r →ₗ[ℝ] ChartL2 d r where
  toFun φ := (test_memLp d r φ).toLp φ.val
  map_add' φ ψ := (test_memLp d r φ).toLp_add (test_memLp d r ψ)
  map_smul' c φ := (test_memLp d r φ).toLp_const_smul c

theorem weakTestPair_eq_inner (d r : ℕ) (u : ChartL2 d r) (φ : compactTests d r) :
    weakTestPair d r u φ = inner ℝ u (testToL2 d r φ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_memLp d r φ).coeFn_toLp] with x hx
  change inner ℝ (u x) (φ.val x) = inner ℝ (u x) _
  change inner ℝ (u x) (φ.val x) = inner ℝ (u x) (((test_memLp d r φ).toLp φ.val) x)
  rw [hx]

def testAction (d r : ℕ) (u : ChartL2 d r) : compactTests d r →ₗ[ℝ] ℝ where
  toFun φ := inner ℝ u (testToL2 d r φ)
  map_add' φ ψ := by simp only [map_add,inner_add_right]
  map_smul' c φ := by simp only [map_smul,inner_smul_right,smul_eq_mul,RingHom.id_apply]

theorem testAction_bound (d r : ℕ) (u : ChartL2 d r) (φ : compactTests d r) :
    ‖testAction d r u φ‖ ≤ ‖u‖ * ‖testToL2 d r φ‖ := by
  change ‖inner ℝ u (testToL2 d r φ)‖ ≤ _
  exact norm_inner_le_norm u (testToL2 d r φ)

def l2Distribution (d r : ℕ) (u : ChartL2 d r) : ChartDistribution d r where
  toLinearMap := testAction d r u
  stagewise K hK := by
    refine ⟨0, ‖u‖ * compactL2Weight d K,
      mul_nonneg (norm_nonneg _) (compactL2Weight_nonneg d K), ?_⟩
    intro φ
    have hb : ∀ x, ‖φ.val x‖ ≤ jetMax 0 φ := by
      intro x
      simpa only [norm_iteratedFDeriv_zero] using stage_global_jet_bound d r K hK φ 0 0 (le_refl 0) x
    have hn := norm_toLp_compact_le d r φ.val
      (test_memLp d r (stageInclusion hK φ)) K hK φ.property.2
      (jetMax 0 φ) (jetMax_nonneg hK 0 φ) hb
    calc
      ‖(testAction d r u).comp (stageInclusion hK) φ‖
          ≤ ‖u‖ * ‖testToL2 d r (stageInclusion hK φ)‖ := testAction_bound d r u _
      _ ≤ ‖u‖ * (jetMax 0 φ * compactL2Weight d K) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (‖u‖ * compactL2Weight d K) * jetMax 0 φ := by ring

theorem l2Distribution_readback (d r : ℕ) (u : ChartL2 d r) (φ : compactTests d r) :
    (l2Distribution d r u).toLinearMap φ = weakTestPair d r u φ :=
  (weakTestPair_eq_inner d r u φ).symm

#print axioms weakTestPair_eq_inner
#print axioms l2Distribution
#print axioms l2Distribution_readback
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
