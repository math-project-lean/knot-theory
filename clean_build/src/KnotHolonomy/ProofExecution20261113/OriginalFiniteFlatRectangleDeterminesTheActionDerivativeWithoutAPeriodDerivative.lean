import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.ConcretePhase
import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy KnotHolonomy.Dots.Interface KnotHolonomy.Handoff20261011
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 6800
open Filter

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatRectangleDeterminesTheActionDerivativeWithoutAPeriodDerivative

theorem the_anchored_two_time_identity_and_zero_cubic_derivative_give_the_normalized_action_derivative :
  ∀ (J : Set ℝ) (Ω D S E : ℝ → ℝ) (u v : ℝ),
    u ∈ J → HasDerivAt Ω v u → ContinuousWithinAt D J u →
    HasDerivWithinAt E 0 J u →
    (∀ t ∈ J, S t - S u = E t + 2 * Real.pi * (Ω t - Ω u) * (D t + D u)) →
    HasDerivWithinAt (fun t => S t / (2 * Real.pi ^ 2))
      (2 / Real.pi * D u * v) J u := by
  intro J Ω D S E u v hu hΩ hD hE hrect
  have hEu : E u = 0 := by
    have h := hrect u hu
    simpa only [sub_self, mul_zero, zero_mul, add_zero] using h.symm
  have hΩ' : Tendsto (slope Ω u) (𝓝[J \ {u}] u) (𝓝 v) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hΩ.hasDerivWithinAt
  have hE' := hasDerivWithinAt_iff_tendsto_slope.mp hE
  have hD' : Tendsto D (𝓝[J \ {u}] u) (𝓝 (D u)) :=
    hD.mono (fun _ ht => ht.1)
  have hc : Tendsto (fun _ : ℝ => 2 * Real.pi) (𝓝[J \ {u}] u) (𝓝 (2 * Real.pi)) :=
    tendsto_const_nhds
  have hd : Tendsto (fun _ : ℝ => D u) (𝓝[J \ {u}] u) (𝓝 (D u)) :=
    tendsto_const_nhds
  have hS : HasDerivWithinAt S (0 + 2 * Real.pi * v * (D u + D u)) J u := by
    apply hasDerivWithinAt_iff_tendsto_slope.mpr
    refine (hE'.add ((hc.mul hΩ').mul (hD'.add hd))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, hEu, hrect t ht.1]
    ring
  apply (hS.div_const (2 * Real.pi ^ 2)).congr_deriv
  field_simp [Real.pi_ne_zero]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatRectangleDeterminesTheActionDerivativeWithoutAPeriodDerivative
