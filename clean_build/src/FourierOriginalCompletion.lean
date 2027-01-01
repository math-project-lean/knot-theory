import FourierWeakJetCharacterization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03WeakGraphTarget
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03Onto

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped Topology ENNReal BigOperators
open MeasureTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.FourierWeakJetCharacterization

namespace P038.FourierOriginalCompletion

/-- Exact original completion; the stored source/type and its insertion are retained. -/
def originalWeakJetEquiv (d r m : ℕ) : SchwartzGraphCompletion d r m ≃ WeakJetData d r m where
  toFun := completedWeakJet d r m
  invFun := weakJetToGraphCompletion d r m
  left_inv u := completedWeakJet_injective d r m (completedWeakJet_inverse d r m _)
  right_inv := completedWeakJet_inverse d r m

/-- Fourier order is characterized on the exact original graph completion, all finite m. -/
def originalCompletedFourierEquiv (d r m : ℕ) :
    SchwartzGraphCompletion d r m ≃ FourierDomain d r m :=
  (originalWeakJetEquiv d r m).trans (originalEquiv d r m)

@[simp] theorem completed_fourier_zeroth (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    (originalCompletedFourierEquiv d r m u).val =
      completedWeakSlot d r m (zeroJetIndex d m) u := rfl

theorem completed_fourier_energy (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    lowerConstant m * fourierEnergy (originalCompletedFourierEquiv d r m u) ≤
        jetEnergy (completedWeakJet d r m u) ∧
      jetEnergy (completedWeakJet d r m u) ≤
        upperConstant m * fourierEnergy (originalCompletedFourierEquiv d r m u) :=
  original_energy_bounds (completedWeakJet d r m u)

@[simp] theorem actual_core_insertion (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    (originalCompletedFourierEquiv d r m (f : SchwartzGraphCompletion d r m)).val =
      (schwartzReadout d r m f).toLp 2 volume :=
  completedWeakJet_zero_core d r m f

@[simp] theorem original_inverse_pairing (d r m : ℕ) (u : FourierDomain d r m)
    (φ : compactTests d r) :
    weakTestPair d r
      (completedWeakSlot d r m (zeroJetIndex d m)
        ((originalCompletedFourierEquiv d r m).symm u)) φ =
      weakTestPair d r u.val φ := by
  have h := congrArg Subtype.val ((originalCompletedFourierEquiv d r m).apply_symm_apply u)
  change completedWeakSlot d r m (zeroJetIndex d m)
    ((originalCompletedFourierEquiv d r m).symm u) = u.val at h
  rw [h]

end P038.FourierOriginalCompletion
