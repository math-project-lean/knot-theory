import ReconstructedNegativeFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open scoped InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeFiniteFourier
open P038.FourierWeightedReal P038.NegativeFourierDual
namespace P038.ReconstructedNegativeUnique

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {d r m : ℕ}

/-- The unchanged original dense Schwartz insertion determines the real
Fourier representative of an actual physical reconstruction uniquely. -/
theorem of_tests (R : SchwartzGraphCompletion d r m →L[ℝ] H)
    (T : StrongDual ℝ H) (z : realSpectrum d r)
    (hz : ∀ f : SchwartzGraphCore d r m,
      T (R (f : SchwartzGraphCompletion d r m)) = inner ℝ z (weightedCore d r m f)) :
    z = P038.ReconstructedNegativeFourier.weightedRepresentative R T := by
  apply representative_unique d r m (P038.ReconstructedNegativeFourier.fromReconstruction R T) z
  intro u
  let L : SchwartzGraphCompletion d r m →L[ℝ] ℝ :=
    (innerSL ℝ z).comp (realSpectrumEquiv d r m).toContinuousLinearMap
  exact UniformSpace.Completion.induction_on
    (p := fun v => L v = T (R v)) u
    (isClosed_eq L.continuous (T.continuous.comp R.continuous))
    (fun f => by
      change inner ℝ z (realSpectrumEquiv d r m (f : SchwartzGraphCompletion d r m)) = _
      rw [realSpectrumEquiv_apply,weightedCompletion_core]
      exact (hz f).symm)

end P038.ReconstructedNegativeUnique
