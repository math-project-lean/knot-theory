import P053RawTargetReconstructionData
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.RawTargetReconstructionData
variable {d r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem scalarLift_ordered (T : NativeOrdered d 0 W) (U : NativeAlternating d 2 W) :
    scalarLift (T 0,U) = (T,U) := by
  apply Prod.ext
  · apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = (0 : Fin 0 → NativeE d) := Subsingleton.elim _ _
    subst v
    rfl
  · rfl

theorem inverse_ordered (G : NativeE d → NativeE r →L[ℝ] (W × NativeAlternating d 2 W))
    (F : NativeE d → (W × NativeAlternating d 2 W) →L[ℝ] NativeE r)
    (z : NativeE d) (T : NativeOrdered d 0 W) (U : NativeAlternating d 2 W)
    (h : G z (F z (T 0,U)) = (T 0,U)) :
    inverse G z (F z (T 0,U)) = (T,U) :=
  (congrArg (scalarLift (d := d)) h).trans (scalarLift_ordered T U)

#print axioms inverse_ordered
end P053.RawTargetReconstructionData
