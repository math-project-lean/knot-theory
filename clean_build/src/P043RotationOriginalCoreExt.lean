import P053N12RawTargetOriginalNativeHodgeInvolution

/-! Full original cores are determined by their actual physical tensors.
The original proved off-axis density extends equality over every axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open Set Function
namespace KnotHolonomy.P043RotationOriginalCoreExt
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalNativePhysicalCore P036OriginalNativeHodgeInvolution
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)

theorem physicalTensor_injective : Injective (physicalTensor S R) := by
  intro s t h
  apply NativeCompactCore.ext_on
  intro i z hz
  exact eqOn_of_nativeOffAxis S i (s.val i) (t.val i)
    (NativeCompactCore.core_smooth s i).continuousOn
    (NativeCompactCore.core_smooth t i).continuousOn (fun y=>by
      apply ContinuousMultilinearMap.ext
      intro v
      exact (physicalTensor_nativeRead S R s i y v).symm.trans
        ((congrArg (fun T=>nativeRead S T i y v) h).trans
          (physicalTensor_nativeRead S R t i y v))) hz

#print axioms physicalTensor_injective
end KnotHolonomy.P043RotationOriginalCoreExt
