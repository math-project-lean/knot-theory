import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCompactMiddle
import KnotHolonomy.ContractRevision20261020.PositiveWeightComplementDifferential
import KnotHolonomy.ContractRevision20261020.PositiveWeightEndLogMetricBound
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth compact ambient exhaustion cutoffs built from the ORIGINAL
attached time. Smoothness at the compact-core seam follows from local
constancy, so no smoothness assumption on the totalized time is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261029.ActualAmbientStokesCutoff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

def stokesCutoffScalar (n : ℕ) (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t - ((n : ℝ)+2))

theorem stokesCutoffScalar_contDiff (n : ℕ) : ContDiff ℝ ∞ (stokesCutoffScalar n) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem stokesCutoffScalar_bounds (n : ℕ) (t : ℝ) :
    0 ≤ stokesCutoffScalar n t ∧ stokesCutoffScalar n t ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem stokesCutoffScalar_eq_one (n : ℕ) (t : ℝ) (ht : t ≤ (n : ℝ)+2) :
    stokesCutoffScalar n t = 1 := by
  rw [stokesCutoffScalar, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem stokesCutoffScalar_eq_zero (n : ℕ) (t : ℝ) (ht : (n : ℝ)+3 ≤ t) :
    stokesCutoffScalar n t = 0 := by
  rw [stokesCutoffScalar, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem smoothTransition_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
    |deriv Real.smoothTransition t| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn (deriv Real.smoothTransition) (Icc (-1 : ℝ) 2))
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro t
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · exact (hB t ht).trans (le_max_right _ _)
  · have hd : deriv Real.smoothTransition t = 0 := by
      rcases lt_or_ge t (-1) with hl | hl
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (show t < 0 by linarith)] with x hx
          exact Real.smoothTransition.zero_of_nonpos hx.le
        rw [he.deriv_eq, deriv_const]
      · have hr : 2 < t := lt_of_not_ge (fun h => ht ⟨hl,h⟩)
        have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (show 1 < t by linarith)] with x hx
          exact Real.smoothTransition.one_of_one_le hx.le
        rw [he.deriv_eq, deriv_const]
    rw [hd,abs_zero]
    exact le_max_left _ _

theorem stokesCutoffScalar_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (stokesCutoffScalar n)
      (-deriv Real.smoothTransition (t-((n : ℝ)+2))) t := by
  have h := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
    (t-((n : ℝ)+2))).hasDerivAt.comp t ((hasDerivAt_id t).sub_const ((n : ℝ)+2))
  convert! (hasDerivAt_const t (1 : ℝ)).fun_sub h using 1 <;>
    simp only [stokesCutoffScalar, Pi.sub_apply, Function.comp_def, id_eq, zero_sub, mul_one]

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualAmbientStokesCutoff (n : ℕ) (p : Completion.Ambient d) : ℝ :=
  stokesCutoffScalar n (actualAttachedTime d p)

theorem actualAmbientStokesCutoff_contMDiff (n : ℕ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (actualAmbientStokesCutoff (d := d) n) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro p
  by_cases ht : 0 < actualAttachedTime d p
  · exact (stokesCutoffScalar_contDiff n).contMDiff.contMDiffAt.comp p
      (actualAttachedTime_contMDiffAt_of_pos G ht)
  · have hlt : actualAttachedTime d p < (n : ℝ)+2 := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [le_of_not_gt ht]
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(actualAttachedTime_continuous d).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hlt)] with q hq
    exact stokesCutoffScalar_eq_one n _ hq.le

theorem actualAmbientStokesCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (actualAmbientStokesCutoff (d := d) n) := by
  apply (nativeAttachedTime_sublevel_isCompact d ((n : ℝ)+3)).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal
  · intro p hp
    by_contra h
    exact hp (stokesCutoffScalar_eq_zero n _ (le_of_not_ge h))
  · exact isClosed_le (actualAttachedTime_continuous d) continuous_const

theorem actualAmbientStokesCutoff_eventually_one (p : Completion.Ambient d) :
    ∀ᶠ n : ℕ in atTop, actualAmbientStokesCutoff n p = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (actualAttachedTime d p)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply stokesCutoffScalar_eq_one
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem actualAmbientStokesCutoff_tendsto_one (p : Completion.Ambient d) :
    Tendsto (fun n : ℕ => actualAmbientStokesCutoff n p) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [actualAmbientStokesCutoff_eventually_one p] with n hn
  exact hn.symm

theorem actualAmbientStokesCutoff_complement_deriv_zero
    (n : ℕ) (q : Complement G) (ht : actualAttachedTime d q.val ≤ (n : ℝ)+1) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mvfderiv (𝓡 4) (fun x : Complement G => actualAmbientStokesCutoff n x.val) q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hc : Continuous (fun x : Complement G => actualAttachedTime d x.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  have he : (fun x : Complement G => actualAmbientStokesCutoff n x.val) =ᶠ[𝓝 q]
      fun _ => (1 : ℝ) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show actualAttachedTime d q.val < (n : ℝ)+2 by linarith))] with x hx
    exact stokesCutoffScalar_eq_one n _ hx.le
  simp only [mvfderiv, he.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]

#print axioms actualAmbientStokesCutoff_contMDiff
#print axioms actualAmbientStokesCutoff_hasCompactSupport
#print axioms actualAmbientStokesCutoff_complement_deriv_zero
end KnotHolonomy.ContractRevision20261029.ActualAmbientStokesCutoff
end
