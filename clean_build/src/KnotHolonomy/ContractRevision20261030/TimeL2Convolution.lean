/-
Copyright (c) 2026 Djalil Chafai

The compact convolution/Fubini argument is adapted from
GinibrePoincare/Analysis/LebesgueL2Convolution.lean in
https://github.com/djalilchafai/ginibre-poincare,
commit a1b2ba84e7dad8ba11b5c49a18b986a762a00a41.
Original source SHA256: 1b5033e05c47d16c8476ad66457160a4bd45609022c7ec54fb20561ee96541bc.
The average/test pairing argument adapts LebesgueL2Mollification.lean,
SHA256: 438bc3b804dcc7bff4c8708d7d032e20e86bc5f9f0fa9eb4be00f0932b76fed1.
Upstream: Lean 4.35.0-rc2, mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Current: Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
This adaptation uses real time and Banach-valued functions. It imports no
configuration-space or Ginibre definition, measure, estimate, or domain.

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

import KnotHolonomy.ContractRevision20261030.TimeL2BumpAverage
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder

/-! SOURCE DRAFT until a matching kernel-on build receipt exists.

The concrete compact Banach-valued time convolution represents the same
Bochner L2 average. Only the required norm contraction is exported; no strong
convergence theorem, graph preservation, or evolution estimate is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal

namespace KnotHolonomy.ContractRevision20261030.TimeL2Convolution
open TimeL2BumpAverage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Scalar L2 tests give genuine Banach-valued continuous linear pairings. -/
def timeL2TestPairing (θ : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp V 2 (volume : Measure ℝ) →L[ℝ] V :=
  (lsmul ℝ ℝ).lpPairing volume 2 2 θ

theorem timeL2TestPairing_apply (θ : Lp ℝ 2 (volume : Measure ℝ))
    (u : Lp V 2 (volume : Measure ℝ)) :
    timeL2TestPairing θ u = ∫ t, θ t • u t := by
  exact (lsmul ℝ ℝ).lpPairing_eq_integral θ u

theorem timeL2BumpAverage_test_pairing (φ : ContDiffBump (0 : ℝ))
    (u : Lp V 2 (volume : Measure ℝ)) (θ : ℝ → ℝ) (hθ : MemLp θ 2 volume) :
    (∫ t, θ t • timeL2BumpAverage φ u t) =
      ∫ y, φ.normed volume y • (∫ t, θ t • u (t - y)) := by
  let L : Lp V 2 (volume : Measure ℝ) →L[ℝ] V := timeL2TestPairing (hθ.toLp θ)
  have hL (v : Lp V 2 (volume : Measure ℝ)) : L v = ∫ t, θ t • v t := by
    rw [show L v = timeL2TestPairing (hθ.toLp θ) v from rfl,
      timeL2TestPairing_apply]
    apply integral_congr_ae
    filter_upwards [hθ.coeFn_toLp] with t ht
    rw [ht]
  calc
    _ = L (timeL2BumpAverage φ u) := (hL _).symm
    _ = ∫ y, L (φ.normed volume y • timeL2Translate y u) := by
      unfold timeL2BumpAverage
      exact (L.integral_comp_comm (integrable_timeL2BumpIntegrand φ u)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      dsimp only
      rw [map_smul, hL]
      congr 1
      apply integral_congr_ae
      filter_upwards [timeL2Translate_ae y u] with t ht
      rw [ht]

/-- Fubini with the actual scalar bump and a compact scalar test. -/
theorem integral_timeBumpConvolution_smul_test (φ : ContDiffBump (0 : ℝ))
    (f : ℝ → V) (θ : ℝ → ℝ) (hf : Integrable f volume)
    (hθ : Continuous θ) (hc : HasCompactSupport θ) :
    (∫ t, θ t • (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) t) =
      ∫ y, φ.normed volume y • (∫ t, θ t • f (t - y)) := by
  obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support hc
  have hb : Integrable (fun p : ℝ × ℝ =>
      φ.normed volume p.2 • f (p.1 - p.2)) (volume.prod volume) := by
    simpa only [lsmul_apply] using
      φ.integrable_normed.convolution_integrand (lsmul ℝ ℝ) hf
  have hi : Integrable (fun p : ℝ × ℝ =>
      θ p.1 • (φ.normed volume p.2 • f (p.1 - p.2))) (volume.prod volume) :=
    hb.bdd_smul C (hθ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p => hC p.1))
  calc
    _ = ∫ t, ∫ y, θ t • (φ.normed volume y • f (t - y)) := by
      simp only [convolution_lsmul, integral_smul]
    _ = ∫ y, ∫ t, θ t • (φ.normed volume y • f (t - y)) :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      dsimp only
      rw [← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => smul_comm (θ t) (φ.normed volume y) (f (t-y)))

theorem memLp_timeBumpConvolution_compact (φ : ContDiffBump (0 : ℝ))
    (f : ℝ → V) (hf : MemLp f 2 volume) (hc : HasCompactSupport f) :
    MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume :=
  (φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (n := ⊤)) (hf.locallyIntegrable (by simp))).continuous.memLp_of_hasCompactSupport
      (φ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc)

/-- The actual Banach-valued compact convolution represents the same L2 average. -/
theorem timeL2BumpAverage_convolution_ae (φ : ContDiffBump (0 : ℝ))
    (f : ℝ → V) (hf : MemLp f 2 volume) (hc : HasCompactSupport f) :
    (timeL2BumpAverage φ (hf.toLp f) : ℝ → V) =ᵐ[volume]
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) := by
  have hfl := hf.locallyIntegrable (by simp)
  have hfi : Integrable f volume := by
    have hi : IntegrableOn f (tsupport f) volume := hfl.integrableOn_isCompact hc
    apply hi.integrable_of_forall_notMem_eq_zero
    exact fun t ht => image_eq_zero_of_notMem_tsupport ht
  have hcl : LocallyIntegrable (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) volume :=
    (memLp_timeBumpConvolution_compact φ f hf hc).locallyIntegrable (by simp)
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (timeL2BumpAverage φ (hf.toLp f))).locallyIntegrable (by simp)) hcl
  intro θ hθ hθc
  have hθLp : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  calc
    _ = ∫ y, φ.normed volume y • (∫ t, θ t • (hf.toLp f) (t-y)) :=
      timeL2BumpAverage_test_pairing φ (hf.toLp f) θ hθLp
    _ = ∫ y, φ.normed volume y • (∫ t, θ t • f (t-y)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      dsimp only
      congr 1
      apply integral_congr_ae
      have he : ∀ᵐ t ∂(volume : Measure ℝ),
          (hf.toLp f) (t + (-y)) = f (t + (-y)) :=
        (eventually_add_right_iff volume (-y)).mpr hf.coeFn_toLp
      filter_upwards [he] with t ht
      simpa only [sub_eq_add_neg] using congrArg (fun v => θ t • v) ht
    _ = _ := (integral_timeBumpConvolution_smul_test φ f θ hfi hθ.continuous hθc).symm

/-- Pointwise normalized compact convolution contracts the actual Banach-valued L2 norm. -/
theorem eLpNorm_timeBumpConvolution_le (φ : ContDiffBump (0 : ℝ))
    (f : ℝ → V) (hf : MemLp f 2 volume) (hc : HasCompactSupport f) :
    (eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal := by
  have hm := memLp_timeBumpConvolution_compact φ f hf hc
  have he : hm.toLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) =
      timeL2BumpAverage φ (hf.toLp f) := by
    apply Lp.ext
    exact hm.coeFn_toLp.trans (timeL2BumpAverage_convolution_ae φ f hf hc).symm
  have h := norm_timeL2BumpAverage_le φ (hf.toLp f)
  simpa only [← he, Lp.norm_toLp] using h

#print axioms timeL2TestPairing_apply
#print axioms timeL2BumpAverage_test_pairing
#print axioms integral_timeBumpConvolution_smul_test
#print axioms memLp_timeBumpConvolution_compact
#print axioms timeL2BumpAverage_convolution_ae
#print axioms eLpNorm_timeBumpConvolution_le

end KnotHolonomy.ContractRevision20261030.TimeL2Convolution
end
