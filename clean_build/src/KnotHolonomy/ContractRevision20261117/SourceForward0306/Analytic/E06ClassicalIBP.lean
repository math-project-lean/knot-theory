import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06SmoothJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem continuous_compact_inner_integrable (d r : ℕ) (f : NativeE d → NativeE r)
    (hf : Continuous f) (φ : compactTests d r) :
    Integrable (fun x => inner ℝ (f x) (φ.val x)) volume := by
  apply (hf.inner φ.property.1.continuous).integrable_of_hasCompactSupport
  apply (compactTest_hasCompactSupport d r φ).mono
  intro x hx
  by_contra hz
  have hh : φ.val x = 0 := not_not.mp hz
  exact hx (by simp only [hh,inner_zero_right])

theorem smooth_compact_directional_ibp (d r : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ ∞ f) (v : NativeE d) (φ : compactTests d r) :
    (∫ x : NativeE d, inner ℝ (fderiv ℝ f x v) (φ.val x)) =
      -(∫ x : NativeE d, inner ℝ (f x) ((directionalCompactTest d r v φ).val x)) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : Continuous (fun x => fderiv ℝ f x v) :=
    hfd.continuous.clm_apply continuous_const
  have hi1 := continuous_compact_inner_integrable d r _ hd φ
  have hi2 := continuous_compact_inner_integrable d r f hf.continuous (directionalCompactTest d r v φ)
  have hi0 := continuous_compact_inner_integrable d r f hf.continuous φ
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := f) (g := φ.val) (v := v) hi1 hi2 hi0
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => φ.property.1.differentiable (by simp) x)
  change (∫ x : NativeE d, inner ℝ (f x) (fderiv ℝ φ.val x v)) =
    -(∫ x : NativeE d, inner ℝ (fderiv ℝ f x v) (φ.val x)) at h
  change (∫ x : NativeE d, inner ℝ (fderiv ℝ f x v) (φ.val x)) =
    -(∫ x : NativeE d, inner ℝ (f x) (fderiv ℝ φ.val x v))
  linarith

/-- Actual vector-valued fundamental lemma using every E01 compact test.
This is a theorem, not an assumed distribution embedding. -/
theorem ae_eq_of_compact_test_pairing (d r : ℕ) (f g : NativeE d → NativeE r)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (heq : ∀ φ : compactTests d r,
      (∫ x : NativeE d, inner ℝ (f x) (φ.val x)) =
        ∫ x : NativeE d, inner ℝ (g x) (φ.val x)) : f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro a ha hc
  apply (ext_iff_inner_left ℝ).mpr
  intro v
  rw [scalarVectorTest_integral_readback d r f hf a ha hc v,
    scalarVectorTest_integral_readback d r g hg a ha hc v]
  exact heq (scalarVectorTest d r a ha hc v)

end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.smooth_compact_directional_ibp
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.ae_eq_of_compact_test_pairing
