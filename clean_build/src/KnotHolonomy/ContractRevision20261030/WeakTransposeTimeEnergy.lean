import KnotHolonomy.ContractRevision20261030.WeakClosedGraphTimeEnergy
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
SOURCE_ONLY until the exact unchanged kernel-on receipt passes.

Only the weak transpose direction needed for the actual adjoint kernel.
The unknown and forcing are in L2; no separate L2 time derivative or
graph output of the rough unknown is assumed. Translated time tests and
the same self-adjoint graph put the mollified pair in that graph, where
the existing smooth energy theorem applies. The original L2 estimate
then follows from the already used approximate-identity/Fatou direction.

The actual physical end encoding and its weak test equation are separate
caller obligations. This lemma does not identify a new adjoint domain.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ENNReal ContDiff Convolution

namespace KnotHolonomy.ContractRevision20261030.WeakTransposeTimeEnergy
open SmoothClosedGraphTimeEnergy TimeL2Convolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem real_time_convolution_inner
    (rho : ℝ → ℝ) (hrho : Continuous rho) (hc : HasCompactSupport rho)
    (U : ℝ → H) (hU : LocallyIntegrable U volume) (x : ℝ) (v : H) :
    inner ℝ ((rho ⋆[lsmul ℝ ℝ, volume] U) x) v =
      ∫ t, rho (x-t) * inner ℝ (U t) v := by
  have hi : Integrable (fun t => rho (x-t) • U t) volume := by
    simpa only [lsmul_apply] using
      (hc.convolutionExists_left (lsmul ℝ ℝ) hrho hU x).integrable_swap
  simp only [convolution_lsmul_swap]
  calc
    inner ℝ (∫ t, rho (x-t) • U t) v =
        inner ℝ v (∫ t, rho (x-t) • U t) := real_inner_comm _ _
    _ = ∫ t, inner ℝ v (rho (x-t) • U t) := (integral_inner hi v).symm
    _ = _ := by simp only [real_inner_smul_right,real_inner_comm v]

/-- Test only against pairs in the SAME graph. Maximality is supplied by
the original self-adjointness, after any required real scalar shift. -/
theorem timeBumpConvolution_mem_graph_of_transpose_tests
    (G : Submodule ℝ (H × H))
    (hmax : ∀ a b : H,
      (∀ v w : H, (v,w) ∈ G → inner ℝ b v = inner ℝ a w) → (a,b) ∈ G)
    (sigma : ℝ) (hsigma : |sigma| = 1)
    (U F : ℝ → H) (hU : LocallyIntegrable U volume) (hF : LocallyIntegrable F volume)
    (hw : ∀ (v w : H), (v,w) ∈ G →
      ∀ (theta : ℝ → ℝ), ContDiff ℝ ∞ theta → HasCompactSupport theta →
        -(∫ t, deriv theta t * inner ℝ (U t) v) +
          sigma * (∫ t, theta t * inner ℝ (U t) w) =
            ∫ t, theta t * inner ℝ (F t) v)
    (phi : ContDiffBump (0 : ℝ)) (x : ℝ) :
    ((phi.normed volume ⋆[lsmul ℝ ℝ, volume] U) x,
      sigma • ((phi.normed volume ⋆[lsmul ℝ ℝ, volume] F) x -
        deriv (phi.normed volume ⋆[lsmul ℝ ℝ, volume] U) x)) ∈ G := by
  let rho : ℝ → ℝ := phi.normed volume
  have hrho : ContDiff ℝ ∞ rho := phi.contDiff_normed
  have hc : HasCompactSupport rho := phi.hasCompactSupport_normed
  have hd : HasDerivAt (rho ⋆[lsmul ℝ ℝ, volume] U)
      ((deriv rho ⋆[lsmul ℝ ℝ, volume] U) x) x :=
    hc.hasDerivAt_convolution_left (lsmul ℝ ℝ) (hrho.of_le (by simp)) hU x
  have hsquare : sigma * sigma = 1 := by
    nlinarith [sq_abs sigma]
  apply hmax
  intro v w hvw
  let theta : ℝ → ℝ := fun t => rho (x-t)
  have ht : ContDiff ℝ ∞ theta := hrho.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport theta := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hdt (t : ℝ) : deriv theta t = -deriv rho (x-t) := deriv_comp_const_sub rho x t
  have he := hw v w hvw theta ht htc
  simp_rw [hdt, neg_mul] at he
  rw [integral_neg, neg_neg] at he
  have hiD : inner ℝ (deriv (rho ⋆[lsmul ℝ ℝ, volume] U) x) v =
      ∫ t, deriv rho (x-t) * inner ℝ (U t) v := by
    rw [hd.deriv]
    exact real_time_convolution_inner (deriv rho) (hrho.continuous_deriv (by simp))
      hc.deriv U hU x v
  have hiU := real_time_convolution_inner rho hrho.continuous hc U hU x w
  have hiF := real_time_convolution_inner rho hrho.continuous hc F hF x v
  have hrelation :
      inner ℝ ((rho ⋆[lsmul ℝ ℝ, volume] F) x) v -
        inner ℝ (deriv (rho ⋆[lsmul ℝ ℝ, volume] U) x) v =
          sigma * inner ℝ ((rho ⋆[lsmul ℝ ℝ, volume] U) x) w := by
    rw [hiD,hiU,hiF]
    change (∫ t, rho (x-t)*inner ℝ (F t) v) -
        (∫ t, deriv rho (x-t)*inner ℝ (U t) v) =
          sigma*(∫ t, rho (x-t)*inner ℝ (U t) w)
    change (∫ t, deriv rho (x-t)*inner ℝ (U t) v) +
        sigma*(∫ t, rho (x-t)*inner ℝ (U t) w) =
          ∫ t, rho (x-t)*inner ℝ (F t) v at he
    linarith
  change inner ℝ (sigma • ((rho ⋆[lsmul ℝ ℝ, volume] F) x -
    deriv (rho ⋆[lsmul ℝ ℝ, volume] U) x)) v =
      inner ℝ ((rho ⋆[lsmul ℝ ℝ, volume] U) x) w
  rw [real_inner_smul_left,inner_sub_left,hrelation,← mul_assoc,hsquare,one_mul]

theorem timeBumpConvolution_transpose_gap_energy
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hsym : ∀ a b c d : H, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (hmax : ∀ a b : H,
      (∀ v w : H, (v,w) ∈ G → inner ℝ b v = inner ℝ a w) → (a,b) ∈ G)
    (gamma sigma : ℝ) (hgamma : 0 ≤ gamma) (hsigma : |sigma| = 1)
    (hgap : ∀ a b : H, (a,b) ∈ G → gamma * ‖a‖ ≤ ‖b‖)
    (U F : ℝ → H) (hU2 : MemLp U 2 volume) (hF2 : MemLp F 2 volume)
    (hcU : HasCompactSupport U) (hcF : HasCompactSupport F)
    (hw : ∀ (v w : H), (v,w) ∈ G →
      ∀ (theta : ℝ → ℝ), ContDiff ℝ ∞ theta → HasCompactSupport theta →
        -(∫ t, deriv theta t * inner ℝ (U t) v) +
          sigma * (∫ t, theta t * inner ℝ (U t) w) =
            ∫ t, theta t * inner ℝ (F t) v)
    (phi : ContDiffBump (0 : ℝ)) :
    gamma * (eLpNorm (phi.normed volume ⋆[lsmul ℝ ℝ, volume] U) 2 volume).toReal ≤
      (eLpNorm F 2 volume).toReal := by
  let UM := phi.normed volume ⋆[lsmul ℝ ℝ, volume] U
  let FM := phi.normed volume ⋆[lsmul ℝ ℝ, volume] F
  let ZM : ℝ → H := fun t => sigma • (FM t - deriv UM t)
  have hUl := hU2.locallyIntegrable (by simp)
  have hFl := hF2.locallyIntegrable (by simp)
  have hUMs : ContDiff ℝ ∞ UM :=
    phi.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) phi.contDiff_normed hUl
  have hFMs : ContDiff ℝ ∞ FM :=
    phi.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) phi.contDiff_normed hFl
  have hUMc : HasCompactSupport UM := phi.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hcU
  have hFMc : HasCompactSupport FM := phi.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hcF
  have hZMs : ContDiff ℝ ∞ ZM := contDiff_const.smul (hFMs.sub hUMs.deriv')
  have hZMc : HasCompactSupport ZM :=
    (hFMc.sub hUMc.deriv).comp_left (g := fun z : H => sigma • z) (smul_zero sigma)
  have hUM2 : MemLp UM 2 volume := memLp_timeBumpConvolution_compact phi U hU2 hcU
  have hZM2 : MemLp ZM 2 volume := hZMs.continuous.memLp_of_hasCompactSupport hZMc
  have hdUM2 : MemLp (deriv UM) 2 volume :=
    (hUMs.continuous_deriv (by simp)).memLp_of_hasCompactSupport hUMc.deriv
  have hdZM2 : MemLp (deriv ZM) 2 volume :=
    (hZMs.continuous_deriv (by simp)).memLp_of_hasCompactSupport hZMc.deriv
  have hp (t : ℝ) : (UM t,ZM t) ∈ G :=
    timeBumpConvolution_mem_graph_of_transpose_tests G hmax sigma hsigma U F hUl hFl hw phi t
  have he := smooth_closedGraph_gap_energy G hG hsym gamma sigma hgamma hsigma
    UM ZM (deriv UM) (deriv ZM) hp (fun t => hgap _ _ (hp t))
    (fun t => (hUMs.differentiable (by simp) t).hasDerivAt)
    (fun t => (hZMs.differentiable (by simp) t).hasDerivAt)
    hUM2 hZM2 hdUM2 hdZM2
  have hsquare : sigma * sigma = 1 := by nlinarith [sq_abs sigma]
  have hforce : (fun t => deriv UM t + sigma • ZM t) = FM := by
    funext t
    dsimp only [ZM]
    rw [smul_smul,hsquare,one_smul]
    abel
  rw [hforce] at he
  exact he.trans (eLpNorm_timeBumpConvolution_le phi F hF2 hcF)

private def shrinkingTimeBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private theorem eLpNorm_nonneg_smul_toReal (c : ℝ) (hc : 0 ≤ c) (f : ℝ → H) :
    (eLpNorm (c • f) 2 volume).toReal = c * (eLpNorm f 2 volume).toReal := by
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hc]

/-- The rough unknown needs only L2 and the literal weak transpose tests.
No graph or derivative witness of that rough unknown is an input. -/
theorem weak_transpose_gap_energy
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hsym : ∀ a b c d : H, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (hmax : ∀ a b : H,
      (∀ v w : H, (v,w) ∈ G → inner ℝ b v = inner ℝ a w) → (a,b) ∈ G)
    (gamma sigma : ℝ) (hgamma : 0 ≤ gamma) (hsigma : |sigma| = 1)
    (hgap : ∀ a b : H, (a,b) ∈ G → gamma * ‖a‖ ≤ ‖b‖)
    (U F : ℝ → H) (hU2 : MemLp U 2 volume) (hF2 : MemLp F 2 volume)
    (hcU : HasCompactSupport U) (hcF : HasCompactSupport F)
    (hw : ∀ (v w : H), (v,w) ∈ G →
      ∀ (theta : ℝ → ℝ), ContDiff ℝ ∞ theta → HasCompactSupport theta →
        -(∫ t, deriv theta t * inner ℝ (U t) v) +
          sigma * (∫ t, theta t * inner ℝ (U t) w) =
            ∫ t, theta t * inner ℝ (F t) v) :
    gamma * (eLpNorm U 2 volume).toReal ≤ (eLpNorm F 2 volume).toReal := by
  let USeq (n : ℕ) := (shrinkingTimeBump n).normed volume ⋆[lsmul ℝ ℝ, volume] U
  have hm (n : ℕ) : MemLp (USeq n) 2 volume :=
    memLp_timeBumpConvolution_compact (shrinkingTimeBump n) U hU2 hcU
  have hb (n : ℕ) : eLpNorm (gamma • USeq n) 2 volume ≤ eLpNorm F 2 volume := by
    apply (ENNReal.toReal_le_toReal ((hm n).const_smul gamma).eLpNorm_ne_top hF2.eLpNorm_ne_top).mp
    rw [eLpNorm_nonneg_smul_toReal gamma hgamma]
    exact timeBumpConvolution_transpose_gap_energy G hG hsym hmax gamma sigma hgamma hsigma
      hgap U F hU2 hF2 hcU hcF hw (shrinkingTimeBump n)
  have hsmall : Tendsto (fun n => (shrinkingTimeBump n).rOut) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop, (shrinkingTimeBump n).rOut ≤ 2 * (shrinkingTimeBump n).rIn := by
    apply Eventually.of_forall
    intro n
    change 1 / ((n : ℝ) + 1) ≤ 2 * ((1 / ((n : ℝ) + 1)) / 2)
    linarith
  have ht : ∀ᵐ t ∂volume, Tendsto (fun n => USeq n t) atTop (𝓝 (U t)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hsmall hratio
      (hU2.locallyIntegrable (by simp))
  have hts : ∀ᵐ t ∂volume,
      Tendsto (fun n => (gamma • USeq n) t) atTop (𝓝 ((gamma • U) t)) := by
    filter_upwards [ht] with t ht
    exact tendsto_const_nhds.smul ht
  have he := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
    (fun n => ((hm n).const_smul gamma).aestronglyMeasurable)
    (hU2.const_smul gamma).aestronglyMeasurable hts
  have her := ENNReal.toReal_mono hF2.eLpNorm_ne_top he
  rwa [eLpNorm_nonneg_smul_toReal gamma hgamma] at her

#print axioms timeBumpConvolution_mem_graph_of_transpose_tests
#print axioms timeBumpConvolution_transpose_gap_energy
#print axioms weak_transpose_gap_energy
end KnotHolonomy.ContractRevision20261030.WeakTransposeTimeEnergy
end
