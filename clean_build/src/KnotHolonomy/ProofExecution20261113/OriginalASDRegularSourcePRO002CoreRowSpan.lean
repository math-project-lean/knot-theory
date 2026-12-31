import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreRowSpan

variable {P X Y U0 U1 V0 V2 : Type*} [MeasurableSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U0] [NormedSpace ℝ U0]
  [NormedAddCommGroup U1] [NormedSpace ℝ U1]
  [NormedAddCommGroup V0] [NormedSpace ℝ V0]
  [NormedAddCommGroup V2] [NormedSpace ℝ V2]

/-- The actual paired L2 row identity is linear even when the pointwise
coefficient map has not been separately proved measurable. -/
def actualRowRelation (μ : Measure P)
    (J0 : X →L[ℝ] Lp U0 2 μ) (J1 : X →L[ℝ] Lp U1 2 μ)
    (R0 : Y →L[ℝ] Lp V0 2 μ) (R2 : Y →L[ℝ] Lp V2 2 μ)
    (A : P → (U0 × U1) →ₗ[ℝ] (V0 × V2)) : Submodule ℝ (X × Y) where
  carrier := {z | ∀ᵐ p ∂μ, (R0 z.2 p, R2 z.2 p) = A p (J0 z.1 p, J1 z.1 p)}
  zero_mem' := by
    change ∀ᵐ p ∂μ, (R0 0 p, R2 0 p) = A p (J0 0 p, J1 0 p)
    simp only [map_zero]
    filter_upwards [Lp.coeFn_zero U0 2 μ, Lp.coeFn_zero U1 2 μ,
      Lp.coeFn_zero V0 2 μ, Lp.coeFn_zero V2 2 μ] with p hJ0 hJ1 hR0 hR2
    rw [hJ0, hJ1, hR0, hR2]
    exact (A p).map_zero.symm
  add_mem' := by
    intro z w hz hw
    change ∀ᵐ p ∂μ,
      (R0 (z.2 + w.2) p, R2 (z.2 + w.2) p) = A p (J0 (z.1 + w.1) p, J1 (z.1 + w.1) p)
    simp only [map_add]
    filter_upwards [hz, hw, Lp.coeFn_add (J0 z.1) (J0 w.1),
      Lp.coeFn_add (J1 z.1) (J1 w.1), Lp.coeFn_add (R0 z.2) (R0 w.2),
      Lp.coeFn_add (R2 z.2) (R2 w.2)] with p hzp hwp hJ0 hJ1 hR0 hR2
    rw [hJ0, hJ1, hR0, hR2]
    change (R0 z.2 p, R2 z.2 p) + (R0 w.2 p, R2 w.2 p) =
      A p ((J0 z.1 p, J1 z.1 p) + (J0 w.1 p, J1 w.1 p))
    rw [hzp, hwp, map_add]
  smul_mem' := by
    intro c z hz
    change ∀ᵐ p ∂μ,
      (R0 (c • z.2) p, R2 (c • z.2) p) = A p (J0 (c • z.1) p, J1 (c • z.1) p)
    simp only [map_smul]
    filter_upwards [hz, Lp.coeFn_smul c (J0 z.1), Lp.coeFn_smul c (J1 z.1),
      Lp.coeFn_smul c (R0 z.2), Lp.coeFn_smul c (R2 z.2)] with p hzp hJ0 hJ1 hR0 hR2
    rw [hJ0, hJ1, hR0, hR2]
    change c • (R0 z.2 p, R2 z.2 p) = A p (c • (J0 z.1 p, J1 z.1 p))
    rw [hzp, map_smul]

/-- The exact physical core row equality therefore holds on its entire linear
span, without assuming that the original CoreGraph was already a submodule. -/
theorem the_same_actual_core_rows_hold_on_their_linear_span
    (μ : Measure P)
    (J0 : X →L[ℝ] Lp U0 2 μ) (J1 : X →L[ℝ] Lp U1 2 μ)
    (R0 : Y →L[ℝ] Lp V0 2 μ) (R2 : Y →L[ℝ] Lp V2 2 μ)
    (A : P → (U0 × U1) →ₗ[ℝ] (V0 × V2))
    (core : Set (X × Y))
    (hCore : ∀ z ∈ core, ∀ᵐ p ∂μ,
      (R0 z.2 p, R2 z.2 p) = A p (J0 z.1 p, J1 z.1 p)) :
    ∀ z ∈ Submodule.span ℝ core, ∀ᵐ p ∂μ,
      (R0 z.2 p, R2 z.2 p) = A p (J0 z.1 p, J1 z.1 p) := by
  have hSpan : Submodule.span ℝ core ≤ actualRowRelation μ J0 J1 R0 R2 A :=
    Submodule.span_le.mpr hCore
  exact fun z hz => hSpan hz

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreRowSpan
