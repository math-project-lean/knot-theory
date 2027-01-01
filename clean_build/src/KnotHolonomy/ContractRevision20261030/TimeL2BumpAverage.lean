/-
Copyright (c) 2026 Djalil Chafai

Portions of this file are adapted from GinibrePoincare/Analysis/LebesgueL2Mollification.lean
in https://github.com/djalilchafai/ginibre-poincare
commit a1b2ba84e7dad8ba11b5c49a18b986a762a00a41.
Upstream source SHA256: 438bc3b804dcc7bff4c8708d7d032e20e86bc5f9f0fa9eb4be00f0932b76fed1.
Upstream: Lean 4.35.0-rc2, mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Current: Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
The domain is specialized to ordinary real time. No configuration-space or Ginibre
definition, measure, estimate, or domain assumption is imported.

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

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Real-time translations and normalized bump averages in the original
Banach-valued L2 space. Only contraction of the genuine Bochner average is
asserted here. Identifying its representative with pointwise convolution,
preserving an unbounded closed graph, and deriving a localized evolution
estimate are separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261030.TimeL2BumpAverage

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Translation of an actual L2 class by the ordinary real time parameter. -/
def timeL2Translate (y : ℝ) (u : Lp V 2 (volume : Measure ℝ)) :
    Lp V 2 (volume : Measure ℝ) :=
  DomAddAct.mk (-y) +ᵥ u

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem continuous_timeL2Translate (u : Lp V 2 (volume : Measure ℝ)) :
    Continuous (fun y => timeL2Translate y u) := by
  exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

omit [NormedSpace ℝ V] [CompleteSpace V] in
@[simp] theorem norm_timeL2Translate (y : ℝ) (u : Lp V 2 (volume : Measure ℝ)) :
    ‖timeL2Translate y u‖ = ‖u‖ := by
  exact DomAddAct.norm_vadd_Lp _ _

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem timeL2Translate_ae (y : ℝ) (u : Lp V 2 (volume : Measure ℝ)) :
    (timeL2Translate y u : ℝ → V) =ᵐ[volume] fun t => u (t - y) := by
  have he := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) u
  filter_upwards [he] with t ht
  simpa only [timeL2Translate, Equiv.symm_apply_apply, vadd_eq_add, sub_eq_add_neg,
    add_comm] using ht

/-- The actual Bochner average of time translations with a normalized scalar bump. -/
def timeL2BumpAverage (φ : ContDiffBump (0 : ℝ))
    (u : Lp V 2 (volume : Measure ℝ)) : Lp V 2 (volume : Measure ℝ) :=
  ∫ y, φ.normed volume y • timeL2Translate y u

omit [CompleteSpace V] in
theorem integrable_timeL2BumpIntegrand (φ : ContDiffBump (0 : ℝ))
    (u : Lp V 2 (volume : Measure ℝ)) :
    Integrable (fun y => φ.normed volume y • timeL2Translate y u) :=
  (φ.continuous_normed.smul (continuous_timeL2Translate u)).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.smul_right

/-- A normalized scalar bump contracts the actual real-time Banach-valued L2 norm. -/
theorem norm_timeL2BumpAverage_le (φ : ContDiffBump (0 : ℝ))
    (u : Lp V 2 (volume : Measure ℝ)) :
    ‖timeL2BumpAverage φ u‖ ≤ ‖u‖ := by
  have ht : ‖timeL2BumpAverage φ u‖ ≤ ∫ y, φ.normed volume y * ‖u‖ := by
    apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const ‖u‖)
    exact Eventually.of_forall (fun y => by
      rw [norm_smul, norm_timeL2Translate, Real.norm_eq_abs,
        abs_of_nonneg (φ.nonneg_normed y)])
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using ht

#print axioms continuous_timeL2Translate
#print axioms norm_timeL2Translate
#print axioms timeL2Translate_ae
#print axioms integrable_timeL2BumpIntegrand
#print axioms norm_timeL2BumpAverage_le

end KnotHolonomy.ContractRevision20261030.TimeL2BumpAverage
end
