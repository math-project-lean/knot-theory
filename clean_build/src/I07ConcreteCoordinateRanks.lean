import I07OriginalLocalAdjoint

/-! Constant coordinate choices on the original colour space.  Only frames
are selected; the original chart, metric, Hodge star and operator are retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteCoordinateRanks
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open I07OriginalAdjointOrientation

abbrev Coordinates := EuclideanSpace ℝ (Fin 12)

def sourceComponents : NativeOrdered 4 1 AdjointModel ≃L[ℝ] (Fin 4 → AdjointModel) :=
  (continuousMultilinearCurryFin1 ℝ (NativeE 4) AdjointModel).toContinuousLinearEquiv.trans
    (((EuclideanSpace.equiv (Fin 4) ℝ).arrowCongr
      (ContinuousLinearEquiv.refl ℝ AdjointModel)).trans (ContinuousLinearEquiv.piRing (Fin 4)))

instance source_finiteDimensional : FiniteDimensional ℝ (NativeOrdered 4 1 AdjointModel) :=
  FiniteDimensional.of_injective sourceComponents.toLinearMap sourceComponents.injective

theorem source_rank : Module.finrank ℝ (NativeOrdered 4 1 AdjointModel) = 12 := by
  rw [sourceComponents.toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi_fintype, colour_finrank]

theorem target_components_rank :
    Module.finrank ℝ (AdjointModel × (Fin 3 → AdjointModel)) = 12 := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, colour_finrank]

def sourceFrame : NativeOrdered 4 1 AdjointModel ≃L[ℝ] Coordinates :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [source_rank]; simp [Coordinates])

def targetComponentFrame : (AdjointModel × (Fin 3 → AdjointModel)) ≃L[ℝ] Coordinates :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [target_components_rank]; simp [Coordinates])

theorem sourceFrame_left_inv (v : NativeOrdered 4 1 AdjointModel) :
    sourceFrame.symm (sourceFrame v) = v := sourceFrame.symm_apply_apply v

theorem sourceFrame_right_inv (v : Coordinates) :
    sourceFrame (sourceFrame.symm v) = v := sourceFrame.apply_symm_apply v

theorem targetComponentFrame_left_inv (v : AdjointModel × (Fin 3 → AdjointModel)) :
    targetComponentFrame.symm (targetComponentFrame v) = v :=
  targetComponentFrame.symm_apply_apply v

theorem targetComponentFrame_right_inv (v : Coordinates) :
    targetComponentFrame (targetComponentFrame.symm v) = v :=
  targetComponentFrame.apply_symm_apply v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteCoordinateRanks
