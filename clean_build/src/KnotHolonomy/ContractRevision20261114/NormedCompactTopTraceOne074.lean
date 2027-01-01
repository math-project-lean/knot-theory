import KnotHolonomy.ContractRevision20261114.NormedThreeFormCompactStokes074
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
SOURCE-FIRST / NEW UNBUILT. Genuine normed local top traceONE.
The original unlifted E4/ordered standard frame and existing Alt4_C are
used. An actual stock smooth nonnegative bump with support the unit ball
has POSITIVE integral for this arbitrary Haar mu; its inverse integral
normalizes it. No normalized bump/form/integral1 is supplied as input.
In particular the stock addHaar-only u_int_pos is NOT retagged to mu.

The standard real orientation volumeForm is actually algebraic. Its
proved unit operator bound supplies mkContinuous, then the existing
real-linear map r |-> r*1_C gives an actual complex-valued continuous
alternating4-form. Its ordered original-frame evaluation is proved1.
Multiplication by the normalized bump gives the actual smooth compact
top form, its pointwise b*1_C readback, genuine integrability and trace1.
No new carrier/global instance, finiteQrank or replacement geometry.

This is a normed-space Haar trace normalization only. Native cap flat
frame/physical Gram-density and the single physical1/n comparison,
all-degree simplex integration/deRham/PD remain separate OPEN. No
restricted-measure Haar assumption or SOURCE/Raw/metric/operator change.
This leaf is UNBUILT; exact stock source matches do not give new native
qualification. No Lean/import/guard/probe/PC/network/download/transfer.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.NormedCompactTopTraceOne074

open MeasureTheory Metric
open KnotHolonomy.Dots.SharedGeometry
open scoped Topology BigOperators ContDiff EuclideanSpace

/-- The bump and its normalization are constructed for the SAME Haar mu,
using actual smoothness/compactness/positivity, not a traceONE premise. -/
theorem exists_normalized_compact_smooth_bump
    (μ : Measure E4) [μ.IsAddHaarMeasure] :
    ∃ b : E4 → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x, 0 ≤ b x) ∧ Integrable b μ ∧ (∫ x, b x ∂μ) = 1 := by
  let φ : E4 → ℝ := ExistsContDiffBumpBase.u
  have hφ : ContDiff ℝ ∞ φ := ExistsContDiffBumpBase.u_smooth E4
  have hsφ : HasCompactSupport φ := ExistsContDiffBumpBase.u_compact_support E4
  have hiφ : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hsφ
  let A : ℝ := ∫ x : E4, φ x ∂μ
  have hA : 0 < A := by
    refine (integral_pos_iff_support_of_nonneg
      (fun x => ExistsContDiffBumpBase.u_nonneg x) hiφ).mpr ?_
    change 0 < μ (Function.support (ExistsContDiffBumpBase.u : E4 → ℝ))
    rw [ExistsContDiffBumpBase.u_support E4]
    exact measure_ball_pos μ (0 : E4) zero_lt_one
  let L : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight A⁻¹
  let b : E4 → ℝ := L ∘ φ
  have hb : ContDiff ℝ ∞ b := L.contDiff.comp hφ
  have hsb : HasCompactSupport b := hsφ.comp_left L.map_zero
  have hb0 (x : E4) : 0 ≤ b x := by
    change 0 ≤ φ x * A⁻¹
    exact mul_nonneg (ExistsContDiffBumpBase.u_nonneg x) (inv_nonneg.mpr hA.le)
  have hib : Integrable b μ := hb.continuous.integrable_of_hasCompactSupport hsb
  have hb1 : (∫ x : E4, b x ∂μ) = 1 := by
    change (∫ x : E4, φ x • A⁻¹ ∂μ) = 1
    rw [_root_.integral_smul_const]
    change A * A⁻¹ = 1
    exact mul_inv_cancel₀ hA.ne'
  exact ⟨b, hb, hsb, hb0, hib, hb1⟩

/-- Existing positive ordered-basis volume, bounded into the existing
continuous Alt4 carrier, then composed with r |-> r*1_C. -/
def standardComplexVolume : E4 [⋀^Fin 4]→L[ℝ] ℂ := by
  letI : Fact (Module.finrank ℝ E4 = 4) := ⟨finrank_euclideanSpace_fin⟩
  let e : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let o : Orientation ℝ E4 (Fin 4) := e.toBasis.orientation
  let ν : E4 [⋀^Fin 4]→L[ℝ] ℝ :=
    o.volumeForm.mkContinuous 1 (by
      intro v
      simpa only [Real.norm_eq_abs, one_mul] using o.abs_volumeForm_apply_le v)
  let J : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ)
  exact J.compContinuousAlternatingMap ν

/-- No orientation sign is inferred: the actual basisFun frame is the
original ordered single-vector frame, and det_self fixes its value. -/
theorem standardComplexVolume_frame :
    standardComplexVolume (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) = 1 := by
  letI : Fact (Module.finrank ℝ E4 = 4) := ⟨finrank_euclideanSpace_fin⟩
  let e : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let o : Orientation ℝ E4 (Fin 4) := e.toBasis.orientation
  change o.volumeForm (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) • (1 : ℂ) = 1
  rw [o.volumeForm_robust e rfl]
  have he : (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) = (fun j => e j) := by
    funext j
    symm
    exact EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 4) j
  rw [he]
  have hd : e.toBasis.det (fun j => e j) = 1 := e.toBasis.det_self
  rw [hd]
  exact one_smul ℝ (1 : ℂ)

/-- Actual normalized compact top-form, including its pointwise scalar
coefficient and genuine complex Haar integralONE. No physical1/n yet. -/
theorem exists_compact_topForm_trace_one
    (μ : Measure E4) [μ.IsAddHaarMeasure] :
    ∃ (b : E4 → ℝ) (form : E4 → E4 [⋀^Fin 4]→L[ℝ] ℂ),
      (ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x, 0 ≤ b x) ∧
        Integrable b μ ∧ (∫ x, b x ∂μ) = 1) ∧
      (ContDiff ℝ ∞ form ∧ HasCompactSupport form) ∧
      (∀ x, form x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) = b x • (1 : ℂ)) ∧
      Integrable (fun x => form x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) μ ∧
      (∫ x, form x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) ∂μ) = 1 := by
  obtain ⟨b, hb, hsb, hb0, hib, hb1⟩ := exists_normalized_compact_smooth_bump μ
  let L : ℝ →L[ℝ] (E4 [⋀^Fin 4]→L[ℝ] ℂ) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight standardComplexVolume
  let form : E4 → E4 [⋀^Fin 4]→L[ℝ] ℂ := L ∘ b
  have hform : ContDiff ℝ ∞ form := L.contDiff.comp hb
  have hsform : HasCompactSupport form := hsb.comp_left L.map_zero
  have hv (x : E4) : form x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) =
      b x • (1 : ℂ) := by
    change b x • standardComplexVolume
      (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) = b x • (1 : ℂ)
    rw [standardComplexVolume_frame]
  have he : (fun x => form x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) =
      (fun x => b x • (1 : ℂ)) := funext hv
  have hiform : Integrable (fun x => form x
      (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) μ := by
    rw [he]
    exact hib.smul_const (1 : ℂ)
  have hform1 : (∫ x, form x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) ∂μ) = 1 := by
    rw [he, _root_.integral_smul_const, hb1, one_smul]
  exact ⟨b, form, ⟨hb, hsb, hb0, hib, hb1⟩, ⟨hform, hsform⟩, hv, hiform, hform1⟩

end KnotHolonomy.ContractRevision20261114.NormedCompactTopTraceOne074
