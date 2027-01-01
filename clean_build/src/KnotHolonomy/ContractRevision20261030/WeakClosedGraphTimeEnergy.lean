import KnotHolonomy.ContractRevision20261030.SmoothClosedGraphTimeEnergy
import KnotHolonomy.ContractRevision20261030.TimeWeakConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The required compact-time weak energy direction.  A pair in the
same closed symmetric graph is averaged together, its genuine forcing
is retained, and the existing Lp Fatou theorem passes the estimate to
the original pair. This does not assert actual time L1 or add a graph,
gap, or Sobolev premise to the original physical contract.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ENNReal ContDiff Convolution

namespace KnotHolonomy.ContractRevision20261030.WeakClosedGraphTimeEnergy
open ClosedSubmoduleTimeCalculus SmoothClosedGraphTimeEnergy
open TimeL2Convolution TimeWeakConvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem timeBumpConvolution_pair_mem
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (φ : ContDiffBump (0 : ℝ)) (U Z : ℝ → H)
    (hU : LocallyIntegrable U volume) (hZ : LocallyIntegrable Z volume)
    (hpair : ∀ᵐ t ∂volume, (U t,Z t) ∈ G) (x : ℝ) :
    ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] U) x,
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] Z) x) ∈ G := by
  have hiU : Integrable (fun t => φ.normed volume (x-t) • U t) volume := by
    simpa only [lsmul_apply] using
      ((φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
        (φ.contDiff_normed (μ := volume) (n := ⊤)).continuous hU x).integrable_swap
  have hiZ : Integrable (fun t => φ.normed volume (x-t) • Z t) volume := by
    simpa only [lsmul_apply] using
      ((φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
        (φ.contDiff_normed (μ := volume) (n := ⊤)).continuous hZ x).integrable_swap
  simp only [convolution_lsmul_swap]
  rw [← integral_pair hiU hiZ]
  apply integral_mem_closedSubmodule G hG volume
  filter_upwards [hpair] with t ht
  exact G.smul_mem (φ.normed volume (x-t)) ht

theorem timeBumpConvolution_closedGraph_gap_energy
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hsym : ∀ a b c d : H, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (gamma sigma : ℝ) (hgamma : 0 ≤ gamma) (hsigma : |sigma| = 1)
    (hgap : ∀ a b : H, (a,b) ∈ G → gamma * ‖a‖ ≤ ‖b‖)
    (U Z F : ℝ → H) (hpair : ∀ᵐ t ∂volume, (U t,Z t) ∈ G)
    (hU2 : MemLp U 2 volume) (hZ2 : MemLp Z 2 volume) (hF2 : MemLp F 2 volume)
    (hcU : HasCompactSupport U) (hcZ : HasCompactSupport Z) (hcF : HasCompactSupport F)
    (hw : ∀ (xi : H) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t * inner ℝ (U t) xi) +
        sigma * (∫ t, θ t * inner ℝ (Z t) xi) =
          ∫ t, θ t * inner ℝ (F t) xi)
    (φ : ContDiffBump (0 : ℝ)) :
    gamma * (eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] U) 2 volume).toReal ≤
      (eLpNorm F 2 volume).toReal := by
  let UM := φ.normed volume ⋆[lsmul ℝ ℝ, volume] U
  let ZM := φ.normed volume ⋆[lsmul ℝ ℝ, volume] Z
  let FM := φ.normed volume ⋆[lsmul ℝ ℝ, volume] F
  have hUl := hU2.locallyIntegrable (by simp)
  have hZl := hZ2.locallyIntegrable (by simp)
  have hFl := hF2.locallyIntegrable (by simp)
  have hUM2 : MemLp UM 2 volume := memLp_timeBumpConvolution_compact φ U hU2 hcU
  have hZM2 : MemLp ZM 2 volume := memLp_timeBumpConvolution_compact φ Z hZ2 hcZ
  have hFM2 : MemLp FM 2 volume := memLp_timeBumpConvolution_compact φ F hF2 hcF
  have hZMs : ContDiff ℝ ∞ ZM :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hZl
  have hZMc : HasCompactSupport ZM := φ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hcZ
  have hdZM2 : MemLp (deriv ZM) 2 volume :=
    (hZMs.continuous_deriv (by simp)).memLp_of_hasCompactSupport hZMc.deriv
  have hUMd (t : ℝ) : HasDerivAt UM (FM t - sigma • ZM t) t :=
    hasDerivAt_timeBumpConvolution_of_weak_forced φ U Z F sigma hUl hZl hFl hw t
  have hZMd (t : ℝ) : HasDerivAt ZM (deriv ZM t) t :=
    (hZMs.differentiable (by simp) t).hasDerivAt
  have hp (t : ℝ) : (UM t,ZM t) ∈ G :=
    timeBumpConvolution_pair_mem G hG φ U Z hUl hZl hpair t
  have he := smooth_closedGraph_gap_energy G hG hsym gamma sigma hgamma hsigma
    UM ZM (fun t => FM t - sigma • ZM t) (deriv ZM) hp
    (fun t => hgap _ _ (hp t)) hUMd hZMd hUM2 hZM2
    (hFM2.sub (hZM2.const_smul sigma)) hdZM2
  have hfirst : gamma * (eLpNorm UM 2 volume).toReal ≤ (eLpNorm FM 2 volume).toReal := by
    simpa only [sub_add_cancel] using he
  exact hfirst.trans (eLpNorm_timeBumpConvolution_le φ F hF2 hcF)

private def shrinkingTimeBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private theorem eLpNorm_const_smul_toReal (c : ℝ) (hc : 0 ≤ c) (f : ℝ → H) :
    (eLpNorm (c • f) 2 volume).toReal = c * (eLpNorm f 2 volume).toReal := by
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hc]

/-- Weak compact-time coercivity with the SAME forcing. Only the direction
needed by the later actual localized cutoff estimate is proved. -/
theorem weak_closedGraph_gap_energy
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hsym : ∀ a b c d : H, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (gamma sigma : ℝ) (hgamma : 0 ≤ gamma) (hsigma : |sigma| = 1)
    (hgap : ∀ a b : H, (a,b) ∈ G → gamma * ‖a‖ ≤ ‖b‖)
    (U Z F : ℝ → H) (hpair : ∀ᵐ t ∂volume, (U t,Z t) ∈ G)
    (hU2 : MemLp U 2 volume) (hZ2 : MemLp Z 2 volume) (hF2 : MemLp F 2 volume)
    (hcU : HasCompactSupport U) (hcZ : HasCompactSupport Z) (hcF : HasCompactSupport F)
    (hw : ∀ (xi : H) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t * inner ℝ (U t) xi) +
        sigma * (∫ t, θ t * inner ℝ (Z t) xi) =
          ∫ t, θ t * inner ℝ (F t) xi) :
    gamma * (eLpNorm U 2 volume).toReal ≤ (eLpNorm F 2 volume).toReal := by
  let USeq (n : ℕ) := (shrinkingTimeBump n).normed volume ⋆[lsmul ℝ ℝ, volume] U
  have hm (n : ℕ) : MemLp (USeq n) 2 volume :=
    memLp_timeBumpConvolution_compact (shrinkingTimeBump n) U hU2 hcU
  have hb (n : ℕ) : eLpNorm (gamma • USeq n) 2 volume ≤ eLpNorm F 2 volume := by
    apply (ENNReal.toReal_le_toReal ((hm n).const_smul gamma).eLpNorm_ne_top hF2.eLpNorm_ne_top).mp
    rw [eLpNorm_const_smul_toReal gamma hgamma]
    exact timeBumpConvolution_closedGraph_gap_energy G hG hsym gamma sigma hgamma hsigma
      hgap U Z F hpair hU2 hZ2 hF2 hcU hcZ hcF hw (shrinkingTimeBump n)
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
  rwa [eLpNorm_const_smul_toReal gamma hgamma] at her

#print axioms timeBumpConvolution_closedGraph_gap_energy
#print axioms weak_closedGraph_gap_energy
end KnotHolonomy.ContractRevision20261030.WeakClosedGraphTimeEnergy
end
