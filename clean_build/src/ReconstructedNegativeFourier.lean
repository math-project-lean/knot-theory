import NegativeFourierDual
import NegativeMatrixMultiplier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeFiniteFourier
open P038.FourierWeightedReal P038.NegativeFourierDual
namespace P038.ReconstructedNegativeFourier

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) := InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {d r m : ℕ}

/-- A chosen ORIGINAL reconstruction determines the distribution on every
ambient test. This is composition, not a choice of dual extension. -/
def fromReconstruction (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (T : StrongDual ℝ H) : Negative d r m := T.comp R

def weightedRepresentative (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (T : StrongDual ℝ H) : realSpectrum d r := realDualEquiv d r m (fromReconstruction R T)

theorem original_test_readback (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (T : StrongDual ℝ H) (f : SchwartzGraphCore d r m) :
    T (R (f : SchwartzGraphCompletion d r m)) =
      inner ℝ (weightedRepresentative R T) (weightedCore d r m f) :=
  originalSchwartz_distribution_readback d r m (fromReconstruction R T) f

theorem completion_pairing (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (T : StrongDual ℝ H) (v : SchwartzGraphCompletion d r m) :
    inner ℝ (weightedRepresentative R T) (realSpectrumEquiv d r m v) = T (R v) :=
  representative_pairing d r m (fromReconstruction R T) v

theorem representative_bound (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (T : StrongDual ℝ H) :
    ‖weightedRepresentative R T‖ ≤ inverseConstant m * ‖R‖ * ‖T‖ := by
  calc
    _ ≤ inverseConstant m * ‖fromReconstruction R T‖ := representative_norm_bound d r m _
    _ ≤ inverseConstant m * (‖T‖ * ‖R‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le T R) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Reverse bound uses agreement of the same supported physical functional
with actual localization followed by reconstruction. It requires no global
onto assertion about the positive chart map. -/
theorem physical_norm_bound (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (L : H →L[ℝ] SchwartzGraphCompletion d r m) (T : StrongDual ℝ H)
    (hTL : ∀ h : H, T (R (L h)) = T h) :
    ‖T‖ ≤ forwardConstant m * ‖L‖ * ‖weightedRepresentative R T‖ := by
  have he : T = (fromReconstruction R T).comp L := by
    ext h
    exact (hTL h).symm
  calc
    ‖T‖ = ‖(fromReconstruction R T).comp L‖ := congrArg norm he
    _ ≤ ‖fromReconstruction R T‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (forwardConstant m * ‖weightedRepresentative R T‖) * ‖L‖ :=
      mul_le_mul_of_nonneg_right (dual_norm_bound d r m (fromReconstruction R T)) (norm_nonneg L)
    _ = _ := by ring

/-- Different valid outer cutoffs have the same representative precisely
when their actual reconstructed tests agree for this original functional. -/
theorem independence_on_tests
    (R₁ R₂ : SchwartzGraphCompletion d r m →L[ℝ] H) (T : StrongDual ℝ H)
    (h : ∀ f : SchwartzGraphCore d r m,
      T (R₁ (f : SchwartzGraphCompletion d r m)) =
        T (R₂ (f : SchwartzGraphCompletion d r m))) :
    weightedRepresentative R₁ T = weightedRepresentative R₂ T := by
  apply congrArg (realDualEquiv d r m)
  apply ContinuousLinearMap.ext
  intro v
  exact UniformSpace.Completion.induction_on
    (p := fun z => (fromReconstruction R₁ T) z = (fromReconstruction R₂ T) z) v
    (isClosed_eq (fromReconstruction R₁ T).continuous (fromReconstruction R₂ T).continuous) h

end P038.ReconstructedNegativeFourier
