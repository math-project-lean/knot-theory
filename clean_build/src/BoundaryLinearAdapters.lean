import BoundaryFibreCoordinates
import CutoffCoefficientExtension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261125.P003
open NativeEuclideanL2 P038.Cutoffs
namespace P038.BoundaryLinearAdapters
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber

def forwardMatrix (G : F →L[ℝ] NativeE 12) : NativeE 12 →L[ℝ] NativeE 12 :=
  G.comp P038.BoundaryCoordinates.readout.symm.toContinuousLinearMap

def inverseMatrix (G : NativeE 12 →L[ℝ] F) : NativeE 12 →L[ℝ] NativeE 12 :=
  P038.BoundaryCoordinates.readout.toContinuousLinearMap.comp G

def candidate (U : Set E) (χ : E → ℝ) (G : E → NativeE 12 →L[ℝ] F) :
    SchwartzMap E (NativeE 12) →ₗ[ℝ] (E → F) where
  toFun f := coefficientExtension U χ (fun x => G x (f x))
  map_add' f g := by
    funext x
    by_cases hx : x ∈ U
    · simp only [coefficientExtension_on χ _ x hx,SchwartzMap.add_apply,map_add,smul_add,Pi.add_apply]
    · simp only [coefficientExtension,Set.indicator_of_notMem hx,Pi.add_apply,zero_add]
  map_smul' a f := by
    funext x
    by_cases hx : x ∈ U
    · simp only [coefficientExtension_on χ _ x hx,SchwartzMap.smul_apply,map_smul,Pi.smul_apply]
      exact smul_comm _ _ _
    · simp only [coefficientExtension,Set.indicator_of_notMem hx,Pi.smul_apply,smul_zero]

theorem candidate_smooth (U C : Set E) (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχC : tsupport χ ⊆ C)
    (G : E → NativeE 12 →L[ℝ] F) (hG : ContDiffOn ℝ ∞ G U)
    (f : SchwartzMap E (NativeE 12)) : ContDiff ℝ ∞ (candidate U χ G f) :=
  coefficientExtension_smooth hU hC hCU χ hχ hχC _ (hG.clm_apply f.smooth'.contDiffOn)

end P038.BoundaryLinearAdapters
