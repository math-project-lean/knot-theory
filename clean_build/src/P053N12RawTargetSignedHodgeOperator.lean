import P030ActualGG35E07Receiver
import Lean.Util.CollectAxioms
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ContDiff
namespace KnotHolonomy.P036SignedHodgeOperator
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.FullContracts20261013.ASDGeometry
universe u
abbrev FourModel := Model 4
abbrev FourForm (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  FourModel [⋀^Fin 2]→L[ℝ] W
def e4 : Module.Basis (Fin 4) ℝ FourModel := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
def coord : FourCoordinates FourModel := ContinuousLinearEquiv.refl ℝ FourModel
def dualWedge (k : Fin 6) : FourForm ℝ := pointwiseTwoFormBasis coord k

theorem dualWedge_readback (k j : Fin 6) :
    actualTwoFormFrameCoefficient (dualWedge k) e4 j = if k = j then 1 else 0 := by
  simpa [dualWedge, coord, e4, actualTwoFormFrameCoefficient, coordinateFrame] using
    pointwiseTwoFormBasis_frame (ContinuousLinearEquiv.refl ℝ FourModel) k j

variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
def insertWedge (k : Fin 6) : W →L[ℝ] FourForm W :=
  ({toFun := fun w => (dualWedge k).smulRight w
    map_add' := by intro x y; ext v; simp
    map_smul' := by intro c x; ext v; simp [smul_smul, mul_comm]} :
      W →ₗ[ℝ] FourForm W).mkContinuous ‖dualWedge k‖ (by
        intro w
        apply ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        intro v
        change ‖(dualWedge k v) • w‖ ≤ _
        rw [norm_smul]
        calc
          ‖dualWedge k v‖ * ‖w‖ ≤ (‖dualWedge k‖ * ∏ j, ‖v j‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right ((dualWedge k).le_opNorm v) (norm_nonneg w)
          _ = (‖dualWedge k‖ * ‖w‖) * ∏ j, ‖v j‖ := by ring)

def slot (k : Fin 6) : FourForm W →L[ℝ] W :=
  ({toFun := fun T => actualTwoFormFrameCoefficient T e4 k
    map_add' := by intros; rfl
    map_smul' := by intros; rfl} : FourForm W →ₗ[ℝ] W).mkContinuous
    (∏ j : Fin 2, ‖(![e4 (pairFirst k),e4 (pairSecond k)]) j‖) (by
      intro T
      rw [mul_comm]
      exact T.le_opNorm _)

def ofCoefficients (a : Fin 6 → Fin 6 → ℝ) : FourForm W →L[ℝ] FourForm W :=
  ∑ k, ∑ l, a k l • (insertWedge W k).comp (slot W l)

@[simp] theorem slot_apply (k : Fin 6) (T : FourForm W) :
    slot W k T = actualTwoFormFrameCoefficient T e4 k := rfl
@[simp] theorem insertWedge_apply (k : Fin 6) (w : W) :
    insertWedge W k w = (dualWedge k).smulRight w := rfl

theorem ofCoefficients_readback (a : Fin 6 → Fin 6 → ℝ) (T : FourForm W) (j : Fin 6) :
    actualTwoFormFrameCoefficient (ofCoefficients W a T) e4 j =
      ∑ l, a j l • actualTwoFormFrameCoefficient T e4 l := by
  simp only [ofCoefficients, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, insertWedge_apply, slot_apply,
    actualTwoFormFrameCoefficient, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply]
  change (∑ k, ∑ l, a k l •
    (actualTwoFormFrameCoefficient (dualWedge k) e4 j •
      actualTwoFormFrameCoefficient T e4 l)) = _
  simp only [dualWedge_readback]
  simp
  rfl

theorem ofCoefficients_smooth (a : FourModel → Fin 6 → Fin 6 → ℝ)
    (U : Set FourModel) (ha : ∀ k l, ContDiffOn ℝ ∞ (fun z => a z k l) U) :
    ContDiffOn ℝ ∞ (fun z => ofCoefficients W (a z)) U := by
  letI : NormedSpace ℝ (FourForm W →L[ℝ] FourForm W) := inferInstance
  unfold ofCoefficients
  apply ContDiffOn.sum
  intro k hk
  apply ContDiffOn.sum
  intro l hl
  exact (ha k l).smul_const ((insertWedge W k).comp (slot W l))

#print axioms ofCoefficients_readback
#print axioms ofCoefficients_smooth
end KnotHolonomy.P036SignedHodgeOperator

