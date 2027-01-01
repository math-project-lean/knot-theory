import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06SmoothPairing
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

def scalarVectorTest (d r : ℕ) (g : NativeE d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : NativeE r) : compactTests d r := by
  refine ⟨fun x => g x • v,hg.smul contDiff_const,tsupport g,hc,?_⟩
  intro x hx
  have hz : g x = 0 := by
    by_contra h
    exact hx (subset_closure h)
  simp only [hz,zero_smul]

theorem scalarVectorTest_integral_readback (d r : ℕ) (f : NativeE d → NativeE r)
    (hf : LocallyIntegrable f volume) (g : NativeE d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : NativeE r) :
    inner ℝ v (∫ x : NativeE d, g x • f x) =
      ∫ x : NativeE d, inner ℝ (f x) ((scalarVectorTest d r g hg hc v).val x) := by
  rw [← integral_inner (𝕜 := ℝ) (hf.integrable_smul_left_of_hasCompactSupport hg.continuous hc) v]
  apply integral_congr_ae
  filter_upwards [] with x
  change inner ℝ v (g x • f x) = inner ℝ (f x) (g x • v)
  simp only [inner_smul_right]
  exact congrArg (fun z : ℝ => g x * z) (real_inner_comm _ _)

theorem l2Mollify_ae_smoothTest (d r : ℕ) (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) :
    (l2Mollify d r ε hε u : NativeE d → NativeE r) =ᵐ[volume] smoothTest d r ε hε u := by
  have hL := (Lp.memLp (l2Mollify d r ε hε u)).locallyIntegrable (by norm_num)
  have hS := (smoothTest_contDiff d r ε hε u
    ((Lp.memLp u).locallyIntegrable (by norm_num))).continuous.locallyIntegrable (μ := volume)
  apply ae_eq_of_integral_contDiff_smul_eq hL hS
  intro g hg hc
  apply (ext_iff_inner_left ℝ).mpr
  intro v
  rw [scalarVectorTest_integral_readback d r _ hL g hg hc v,
    scalarVectorTest_integral_readback d r _ hS g hg hc v]
  exact (smoothPairing_compact d r ε hε u (scalarVectorTest d r g hg hc v)).symm

theorem smoothTest_memLp (d r : ℕ) (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) :
    MemLp (smoothTest d r ε hε u) 2 volume := by
  change eLpNorm (smoothTest d r ε hε u) 2 volume < (⊤ : ℝ≥0∞)
  rw [← eLpNorm_congr_ae (l2Mollify_ae_smoothTest d r ε hε u)]
  exact Lp.memLp (l2Mollify d r ε hε u)

theorem smoothTest_toLp (d r : ℕ) (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) :
    (smoothTest_memLp d r ε hε u).toLp (smoothTest d r ε hε u) = l2Mollify d r ε hε u := by
  apply Lp.ext
  exact (smoothTest_memLp d r ε hε u).coeFn_toLp.trans (l2Mollify_ae_smoothTest d r ε hε u).symm

#print axioms l2Mollify_ae_smoothTest
#print axioms smoothTest_memLp
#print axioms smoothTest_toLp
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
