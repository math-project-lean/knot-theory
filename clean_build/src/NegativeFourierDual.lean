import FourierWeightedReal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal BigOperators InnerProductSpace
open MeasureTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers
open P038.FourierWeightedReal

namespace P038.NegativeFourierDual

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal

local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) := by
  exact @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- The negative chart space is the real continuous dual of the exact original
positive graph completion. No choice of an extension off a localized range occurs. -/
abbrev Negative (d r m : ℕ) := StrongDual ℝ (SchwartzGraphCompletion d r m)

/-- Weighted negative Fourier coordinates, obtained by the inverse transpose of
the actual onto E10 map and the real Riesz isometry on the original E08 sector. -/
def realDualEquiv (d r m : ℕ) : Negative d r m ≃L[ℝ] realSpectrum d r :=
  ((realSpectrumEquiv d r m).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (InnerProductSpace.toDual ℝ (realSpectrum d r)).symm.toContinuousLinearEquiv

theorem representative_pairing (d r m : ℕ) (T : Negative d r m)
    (u : SchwartzGraphCompletion d r m) :
    inner ℝ (realDualEquiv d r m T) (realSpectrumEquiv d r m u) = T u := by
  change inner ℝ ((InnerProductSpace.toDual ℝ (realSpectrum d r)).symm
    (T.comp (realSpectrumEquiv d r m).symm.toContinuousLinearMap))
      (realSpectrumEquiv d r m u) = T u
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem representative_unique (d r m : ℕ) (T : Negative d r m)
    (z : realSpectrum d r)
    (hz : ∀ u : SchwartzGraphCompletion d r m,
      inner ℝ z (realSpectrumEquiv d r m u) = T u) :
    z = realDualEquiv d r m T := by
  apply (InnerProductSpace.toDual ℝ (realSpectrum d r)).injective
  ext v
  obtain ⟨u,rfl⟩ := (realSpectrumEquiv d r m).surjective v
  exact (hz u).trans (representative_pairing d r m T u).symm

theorem positive_forward_opNorm (d r m : ℕ) :
    ‖(realSpectrumEquiv d r m).toContinuousLinearMap‖ ≤ forwardConstant m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  exact fun u => (weightedCompletion_bounds d r m u).1

theorem positive_inverse_opNorm (d r m : ℕ) :
    ‖(realSpectrumEquiv d r m).symm.toContinuousLinearMap‖ ≤ inverseConstant m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  have h := (weightedCompletion_bounds d r m ((realSpectrumEquiv d r m).symm z)).2
  have hz : weightedCompletion d r m ((realSpectrumEquiv d r m).symm z) = z :=
    (realSpectrumEquiv d r m).apply_symm_apply z
  change ‖(realSpectrumEquiv d r m).symm z‖ ≤ inverseConstant m * ‖z‖
  simpa only [hz] using h

theorem representative_norm_bound (d r m : ℕ) (T : Negative d r m) :
    ‖realDualEquiv d r m T‖ ≤ inverseConstant m * ‖T‖ := by
  change ‖(InnerProductSpace.toDual ℝ (realSpectrum d r)).symm
    (T.comp (realSpectrumEquiv d r m).symm.toContinuousLinearMap)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (positive_inverse_opNorm d r m) (norm_nonneg T)).trans_eq
      (mul_comm _ _))

theorem inverse_representative_pairing (d r m : ℕ) (z : realSpectrum d r)
    (u : SchwartzGraphCompletion d r m) :
    (realDualEquiv d r m).symm z u = inner ℝ z (realSpectrumEquiv d r m u) := by
  have h := representative_pairing d r m ((realDualEquiv d r m).symm z) u
  rw [(realDualEquiv d r m).apply_symm_apply] at h
  exact h.symm

theorem dual_norm_bound (d r m : ℕ) (T : Negative d r m) :
    ‖T‖ ≤ forwardConstant m * ‖realDualEquiv d r m T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  intro u
  rw [← representative_pairing d r m T u]
  calc
    ‖inner ℝ (realDualEquiv d r m T) (realSpectrumEquiv d r m u)‖ ≤
        ‖realDualEquiv d r m T‖ * ‖realSpectrumEquiv d r m u‖ := norm_inner_le_norm _ _
    _ ≤ ‖realDualEquiv d r m T‖ * (forwardConstant m * ‖u‖) :=
      mul_le_mul_of_nonneg_left (weightedCompletion_bounds d r m u).1 (norm_nonneg _)
    _ = (forwardConstant m * ‖realDualEquiv d r m T‖) * ‖u‖ := by ring

/-- The same distribution on every literal original Schwartz test. -/
theorem originalSchwartz_distribution_readback (d r m : ℕ) (T : Negative d r m)
    (f : SchwartzGraphCore d r m) :
    T (f : SchwartzGraphCompletion d r m) =
      inner ℝ (realDualEquiv d r m T) (weightedCore d r m f) := by
  rw [← representative_pairing d r m T]
  rw [realSpectrumEquiv_apply,weightedCompletion_core]

end P038.NegativeFourierDual
