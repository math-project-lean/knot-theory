import P053N12RawTargetOriginalNativeHodgeLaws

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.P036OriginalNativeHodgeLaws
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeInvolution
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (R : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)

theorem arrowInverse_continuous (a : OriginalNativeArrow S) :
    ContinuousOn (fun x => (originalNativeArrowDerivative S a x).symm.toContinuousLinearMap)
      a.change.source := by
  have hd : ContinuousOn (fun x => (originalNativeArrowDerivative S a x).toContinuousLinearMap)
      a.change.source :=
    (nativeArrowJacobian_smooth (A := originalNativeAtlas S) a).continuousOn
  have hi : ContinuousOn
      (fun x => (originalNativeArrowDerivative S a x).toContinuousLinearMap.inverse)
      a.change.source := by
    intro x hx
    have hinv : (originalNativeArrowDerivative S a x).toContinuousLinearMap.IsInvertible :=
      ⟨originalNativeArrowDerivative S a x, rfl⟩
    have hc : ContinuousAt (fun L : Model 4 →L[ℝ] Model 4 => L.inverse)
        (originalNativeArrowDerivative S a x).toContinuousLinearMap :=
      (hinv.contDiffAt_map_inverse (n := ∞)).continuousAt
    exact hc.comp_continuousWithinAt
      (f := fun y : Model 4 => (originalNativeArrowDerivative S a y).toContinuousLinearMap)
      (hd x hx)
  apply hi.congr
  intro x hx
  symm
  apply ContinuousLinearMap.inverse_eq
  · apply ContinuousLinearMap.ext
    intro v
    exact (originalNativeArrowDerivative S a x).apply_symm_apply v
  · apply ContinuousLinearMap.ext
    intro v
    exact (originalNativeArrowDerivative S a x).symm_apply_apply v


#print axioms arrowInverse_continuous
end KnotHolonomy.P036OriginalNativeHodgeLaws
