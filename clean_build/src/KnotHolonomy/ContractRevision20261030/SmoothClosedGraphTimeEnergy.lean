import KnotHolonomy.ContractRevision20261030.ClosedSubmoduleTimeCalculus
import Mathlib.MeasureTheory.Function.L2Space

/-! The single smooth compact-time energy direction used by the forced
evolution.  The original graph gap will be applied to its mollified pair.
No homogeneous equation, derivative of forcing, functional calculus,
or assertion of the full physical time L1 conclusion is introduced here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.SmoothClosedGraphTimeEnergy
open ClosedSubmoduleTimeCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem integrable_real_inner_of_memLp_two
    {f g : ℝ → H} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t => inner ℝ (f t) (g t)) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ht hs
  rw [ht,hs]

theorem smooth_closedGraph_gap_energy
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hsym : ∀ a b c d : H, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (gamma sigma : ℝ) (hgamma : 0 ≤ gamma) (hsigma : |sigma| = 1)
    (U Z dU dZ : ℝ → H) (hpair : ∀ t, (U t,Z t) ∈ G)
    (hgap : ∀ t, gamma * ‖U t‖ ≤ ‖Z t‖)
    (hU : ∀ t, HasDerivAt U (dU t) t) (hZ : ∀ t, HasDerivAt Z (dZ t) t)
    (hU2 : MemLp U 2 volume) (hZ2 : MemLp Z 2 volume)
    (hdU2 : MemLp dU 2 volume) (hdZ2 : MemLp dZ 2 volume) :
    gamma * (eLpNorm U 2 volume).toReal ≤
      (eLpNorm (fun t => dU t + sigma • Z t) 2 volume).toReal := by
  let u : Lp H 2 (volume : Measure ℝ) := hU2.toLp U
  let z : Lp H 2 (volume : Measure ℝ) := hZ2.toLp Z
  let d : Lp H 2 (volume : Measure ℝ) := hdU2.toLp dU
  have hcross : (∫ t, inner ℝ (dU t) (Z t)) = 0 :=
    integral_cross_eq_zero_of_closed_symmetric_graph G hG hsym U Z dU dZ hpair hU hZ
      (integrable_real_inner_of_memLp_two hU2 hZ2)
      (integrable_real_inner_of_memLp_two hU2 hdZ2)
      (integrable_real_inner_of_memLp_two hdU2 hZ2)
  have hdz : inner ℝ d z = 0 := by
    rw [L2.inner_def]
    calc
      _ = ∫ t, inner ℝ (dU t) (Z t) := by
        apply integral_congr_ae
        filter_upwards [hdU2.coeFn_toLp,hZ2.coeFn_toLp] with t ht hs
        change inner ℝ ((hdU2.toLp dU) t) ((hZ2.toLp Z) t) = _
        rw [ht,hs]
      _ = 0 := hcross
  have hdzs : inner ℝ d (sigma • z) = 0 := by
    rw [inner_smul_right,hdz,mul_zero]
  have hzsign : ‖sigma • z‖ = ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,hsigma,one_mul]
  have hzF : ‖z‖ ≤ ‖d + sigma • z‖ := by
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_real hdzs
    rw [hzsign] at hs
    nlinarith [sq_nonneg ‖d‖,norm_nonneg z,norm_nonneg (d+sigma • z)]
  have hgu : ‖gamma • u‖ ≤ ‖z‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul gamma u,hU2.coeFn_toLp,hZ2.coeFn_toLp] with t ht hu hz
    change ‖(gamma • u) t‖ ≤ ‖(hZ2.toLp Z) t‖
    rw [ht]
    change ‖gamma • (hU2.toLp U) t‖ ≤ ‖(hZ2.toLp Z) t‖
    rw [hu,hz,norm_smul,Real.norm_of_nonneg hgamma]
    exact hgap t
  have hnormU : ‖gamma • u‖ = gamma * (eLpNorm U 2 volume).toReal := by
    rw [norm_smul,Real.norm_of_nonneg hgamma]
    simp only [u,Lp.norm_toLp]
  have hnormF : ‖d + sigma • z‖ =
      (eLpNorm (fun t => dU t + sigma • Z t) 2 volume).toReal := by
    have he : (hdU2.add (hZ2.const_smul sigma)).toLp
        (fun t => dU t + sigma • Z t) = d + sigma • z := rfl
    rw [← he,Lp.norm_toLp]
  rw [← hnormU,← hnormF]
  exact hgu.trans hzF

#print axioms smooth_closedGraph_gap_energy
end KnotHolonomy.ContractRevision20261030.SmoothClosedGraphTimeEnergy
end
