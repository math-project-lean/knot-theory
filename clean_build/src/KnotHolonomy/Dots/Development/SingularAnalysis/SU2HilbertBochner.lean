import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Trace Hilbert L2 and the unchanged actual su(2)-valued Bochner space

The two coefficient norms induce equivalent, generally unequal L2 norms. The maps
below are genuine bounded real-linear inverse maps, with explicit constants. The
Hilbert integral pairing and raw matrix trace remain connected pointwise and a.e.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing
local instance hilbertbochnerModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {B : Type*} [MeasurableSpace B] (μ : Measure B)

abbrev HilbertL2 := Lp HilbertSU2 2 μ
abbrev ActualL2 := Lp su2 2 μ

def toActualL2 : HilbertL2 μ →L[ℝ] ActualL2 μ :=
  toActual.toContinuousLinearMap.compLpL 2 μ

def fromActualL2 : ActualL2 μ →L[ℝ] HilbertL2 μ :=
  toActual.symm.toContinuousLinearMap.compLpL 2 μ

@[simp] theorem fromActualL2_toActualL2 (u : HilbertL2 μ) :
    fromActualL2 μ (toActualL2 μ u) = u := by
  apply Lp.ext
  filter_upwards [toActual.symm.toContinuousLinearMap.coeFn_compLpL (toActualL2 μ u),
    toActual.toContinuousLinearMap.coeFn_compLpL u] with p hb hf
  change fromActualL2 μ (toActualL2 μ u) p = _ at hb
  change toActualL2 μ u p = _ at hf
  rw [hb, hf]
  exact toActual.symm_apply_apply (u p)

@[simp] theorem toActualL2_fromActualL2 (u : ActualL2 μ) :
    toActualL2 μ (fromActualL2 μ u) = u := by
  apply Lp.ext
  filter_upwards [toActual.toContinuousLinearMap.coeFn_compLpL (fromActualL2 μ u),
    toActual.symm.toContinuousLinearMap.coeFn_compLpL u] with p hf hb
  change toActualL2 μ (fromActualL2 μ u) p = _ at hf
  change fromActualL2 μ u p = _ at hb
  rw [hf, hb]
  exact toActual.apply_symm_apply (u p)

/-- This is a continuous linear equivalence, not an isometry of the two different norms. -/
def actualL2Equiv : HilbertL2 μ ≃L[ℝ] ActualL2 μ :=
  ContinuousLinearEquiv.equivOfInverse (toActualL2 μ) (fromActualL2 μ)
    (fromActualL2_toActualL2 μ) (toActualL2_fromActualL2 μ)

theorem norm_toActualL2_le (u : HilbertL2 μ) : ‖toActualL2 μ u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [toActual.toContinuousLinearMap.coeFn_compLpL u] with p h
  change toActualL2 μ u p = _ at h
  rw [h]
  exact norm_toActual_le (u p)

theorem norm_fromActualL2_le (u : ActualL2 μ) :
    ‖fromActualL2 μ u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hbound : ‖toActual.symm.toContinuousLinearMap‖ ≤ Real.sqrt 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro A
    simpa using norm_le_sqrt_two_mul_actual (toActual.symm A)
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right
      ((toActual.symm.toContinuousLinearMap.norm_compLpL_le).trans hbound) (norm_nonneg _))

theorem norm_le_sqrt_two_mul_toActualL2 (u : HilbertL2 μ) :
    ‖u‖ ≤ Real.sqrt 2 * ‖toActualL2 μ u‖ := by
  simpa using norm_fromActualL2_le μ (toActualL2 μ u)

/-- Literal raw-trace integral for the Hilbert L2 pairing, without changing CS conventions. -/
theorem l2_inner_trace (u v : HilbertL2 μ) :
    ⟪u, v⟫_ℝ = ∫ p, -(1 / 2 : ℝ) *
      (Matrix.trace (toMatrix (u p) * toMatrix (v p))).re ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => inner_eq_neg_half_trace (u p) (v p))

/-- The squared Hilbert L2 norm is the normalized negative trace energy. -/
theorem l2_norm_sq_trace (u : HilbertL2 μ) :
    ‖u‖ ^ 2 = ∫ p, -(1 / 2 : ℝ) *
      (Matrix.trace (toMatrix (u p) * toMatrix (u p))).re ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_trace]

/-- The same pairing expressed using the actual su(2)-valued L2 representatives. -/
theorem actual_l2_inner_trace (u v : ActualL2 μ) :
    ⟪fromActualL2 μ u, fromActualL2 μ v⟫_ℝ =
      ∫ p, -(1 / 2 : ℝ) * (Matrix.trace ((u p : Matrix2) * (v p : Matrix2))).re ∂μ := by
  rw [l2_inner_trace]
  apply integral_congr_ae
  filter_upwards [toActual.symm.toContinuousLinearMap.coeFn_compLpL u,
    toActual.symm.toContinuousLinearMap.coeFn_compLpL v] with p hu hv
  change fromActualL2 μ u p = _ at hu
  change fromActualL2 μ v p = _ at hv
  rw [hu, hv]
  simp only [ContinuousLinearEquiv.coe_coe, toMatrix_symm]

/-- Constant actual SU(2) gauge action on Hilbert-valued L2. -/
def gaugeL2 (G : SU2) : HilbertL2 μ →L[ℝ] HilbertL2 μ :=
  (gaugeIsometry G).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ

theorem norm_gaugeL2 (G : SU2) (u : HilbertL2 μ) : ‖gaugeL2 μ G u‖ = ‖u‖ := by
  have hp : ∀ᵐ p ∂μ, ‖gaugeL2 μ G u p‖ = ‖u p‖ := by
    filter_upwards [(gaugeIsometry G).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with p h
    change gaugeL2 μ G u p = _ at h
    rw [h]
    exact (gaugeIsometry G).norm_map (u p)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))

theorem gaugeL2_matrix_ae (G : SU2) (u : HilbertL2 μ) :
    ∀ᵐ p ∂μ, toMatrix (gaugeL2 μ G u p) =
      (G : Matrix2) * toMatrix (u p) * (G⁻¹ : SU2) := by
  filter_upwards [(gaugeIsometry G).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with p h
  change gaugeL2 μ G u p = _ at h
  rw [h]
  exact toMatrix_gaugeLinear G (u p)

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
