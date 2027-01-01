/-
Copyright (c) 2026 Djalil Chafai

The translated-test argument is adapted from
GinibrePoincare/Analysis/WeakDerivativeMollification.lean in
https://github.com/djalilchafai/ginibre-poincare,
commit a1b2ba84e7dad8ba11b5c49a18b986a762a00a41.
Original source SHA256: 555b6573b898e38c7bf8c2298deb8845ab5e1b75e280ad6a6646c0775037d773.
Upstream: Lean 4.35.0-rc2, mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Current: Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
This port uses only real time and the original Hilbert-valued weak-test
format. It imports no Configuration or Ginibre theory.

MIT License

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import KnotHolonomy.ContractRevision20261030.TimeL2Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! SOURCE DRAFT until a matching kernel-on build receipt exists.

Only the weak-to-strong direction needed for compact-time smoothing is
proved here. A translated bump is inserted into the SAME scalar-test weak
equation, with every fixed vector of the SAME Hilbert space. The source is
retained. No strong convergence theorem, graph change, or physical time L1
claim is introduced.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.TimeWeakConvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem hasDerivAt_convolution_of_vector_weak
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (u g : ℝ → V) (hu : LocallyIntegrable u volume)
    (hw : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t • u t) = ∫ t, θ t • g t)
    (x : ℝ) :
    HasDerivAt (ρ ⋆[lsmul ℝ ℝ, volume] u)
      ((ρ ⋆[lsmul ℝ ℝ, volume] g) x) x := by
  let θ : ℝ → ℝ := fun t => ρ (x-t)
  have hθ : ContDiff ℝ ∞ θ := hρ.comp (contDiff_const.sub contDiff_id)
  have hθc : HasCompactSupport θ := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hdθ (t : ℝ) : deriv θ t = -deriv ρ (x-t) :=
    deriv_comp_const_sub ρ x t
  have he := hw θ hθ hθc
  simp_rw [hdθ,neg_smul] at he
  rw [integral_neg,neg_neg] at he
  have hec : ((deriv ρ) ⋆[lsmul ℝ ℝ, volume] u) x =
      (ρ ⋆[lsmul ℝ ℝ, volume] g) x := by
    simpa only [convolution_lsmul_swap,θ] using he
  rw [← hec]
  exact hρc.hasDerivAt_convolution_left (lsmul ℝ ℝ) (hρ.of_le (by simp)) hu x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem vector_weak_of_scalar_tests
    (u g : ℝ → H) (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    (hw : ∀ (xi : H) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t * inner ℝ (u t) xi) = ∫ t, θ t * inner ℝ (g t) xi)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    -(∫ t, deriv θ t • u t) = ∫ t, θ t • g t := by
  have hiu := hu.integrable_smul_left_of_hasCompactSupport
    (hθ.continuous_deriv (by simp)) hθc.deriv
  have hig := hg.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc
  apply ext_inner_left ℝ
  intro xi
  rw [inner_neg_right,← integral_inner hiu,← integral_inner hig]
  simpa only [real_inner_smul_right,real_inner_comm xi] using hw xi θ hθ hθc

/-- A weak time derivative tested against every fixed original H vector
becomes the derivative of the SAME normalized pointwise convolution. -/
theorem hasDerivAt_timeBumpConvolution_of_weak
    (φ : ContDiffBump (0 : ℝ)) (u g : ℝ → H)
    (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    (hw : ∀ (xi : H) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t * inner ℝ (u t) xi) = ∫ t, θ t * inner ℝ (g t) xi)
    (x : ℝ) :
    HasDerivAt (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u)
      ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x) x :=
  hasDerivAt_convolution_of_vector_weak (φ.normed volume) φ.contDiff_normed
    φ.hasCompactSupport_normed u g hu (vector_weak_of_scalar_tests u g hu hg hw) x

/-- The actual source remains on the right: U' + sigma Z = F is smoothed
to the same equality for the same normalized convolution. -/
theorem hasDerivAt_timeBumpConvolution_of_weak_forced
    (φ : ContDiffBump (0 : ℝ)) (U Z F : ℝ → H) (sigma : ℝ)
    (hU : LocallyIntegrable U volume) (hZ : LocallyIntegrable Z volume)
    (hF : LocallyIntegrable F volume)
    (hw : ∀ (xi : H) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t * inner ℝ (U t) xi) +
        sigma * (∫ t, θ t * inner ℝ (Z t) xi) =
          ∫ t, θ t * inner ℝ (F t) xi)
    (x : ℝ) :
    HasDerivAt (φ.normed volume ⋆[lsmul ℝ ℝ, volume] U)
      ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] F) x -
        sigma • (φ.normed volume ⋆[lsmul ℝ ℝ, volume] Z) x) x := by
  let D : ℝ → H := fun t => F t - sigma • Z t
  have hD : LocallyIntegrable D volume := hF.sub (hZ.smul sigma)
  have hweak : ∀ (xi : H) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      -(∫ t, deriv θ t * inner ℝ (U t) xi) = ∫ t, θ t * inner ℝ (D t) xi := by
    intro xi θ hθ hθc
    have hiF := (hF.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc).inner_const (𝕜 := ℝ) xi
    have hiZ := (hZ.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc).inner_const (𝕜 := ℝ) xi
    simp only [real_inner_smul_left] at hiF hiZ
    have he := hw xi θ hθ hθc
    simp only [D,inner_sub_left,real_inner_smul_left,mul_sub]
    have hfactor (t : ℝ) : θ t * (sigma * inner ℝ (Z t) xi) =
        sigma * (θ t * inner ℝ (Z t) xi) := by ring
    simp_rw [hfactor]
    rw [integral_sub hiF (hiZ.const_mul sigma),integral_const_mul]
    linarith
  have hd := hasDerivAt_timeBumpConvolution_of_weak φ U D hU hD hweak x
  have he : (φ.normed volume ⋆[lsmul ℝ ℝ, volume] D) x =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] F) x -
        sigma • (φ.normed volume ⋆[lsmul ℝ ℝ, volume] Z) x := by
    have hiF : Integrable (fun t : ℝ => φ.normed volume (x-t) • F t) volume := by
      simpa only [lsmul_apply] using
        ((φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
          (φ.contDiff_normed (μ := volume) (n := ⊤)).continuous hF x).integrable_swap
    have hiZ : Integrable (fun t : ℝ => φ.normed volume (x-t) • Z t) volume := by
      simpa only [lsmul_apply] using
        ((φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
          (φ.contDiff_normed (μ := volume) (n := ⊤)).continuous hZ x).integrable_swap
    simp only [convolution_lsmul_swap,D,smul_sub]
    have hfactor (t : ℝ) : φ.normed volume (x-t) • (sigma • Z t) =
        sigma • (φ.normed volume (x-t) • Z t) := smul_comm _ _ _
    simp_rw [hfactor]
    have hiSigmaZ : Integrable
        (fun t : ℝ => sigma • (φ.normed volume (x-t) • Z t)) volume := by
      exact hiZ.fun_smul sigma
    rw [integral_sub hiF hiSigmaZ,integral_smul]
  rwa [he] at hd

#print axioms hasDerivAt_timeBumpConvolution_of_weak
#print axioms hasDerivAt_timeBumpConvolution_of_weak_forced

end KnotHolonomy.ContractRevision20261030.TimeWeakConvolution
end
