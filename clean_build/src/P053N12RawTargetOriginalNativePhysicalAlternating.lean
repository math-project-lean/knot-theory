import P053E29RawOriginalNativePhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeTargetJets
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}

abbrev OriginalAlternatingCore
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) :=
  NativeCompactCore.Core (originalNativeAtlas S)
    (fun i => NativeAlternating 4 r (OriginalNativeColour S i)) Ra.toNativeLinearTransport

variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)
variable (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)

/-- Reconstruction of an actual alternating family is still alternating in
the original physical tangent space and original adjoint fibre. -/
def physicalAlternating (s : OriginalAlternatingCore S Ra)
    (q : ASDGeometry.Complement S.completion) :
    (TangentSpace (𝓡 4) q) [⋀^Fin r]→L[ℝ] ASDAdjoint.Fiber S.bundle q :=
  (centerFrame S q).symm.toContinuousLinearMap.compContinuousAlternatingMap
    ((s.val (Sum.inr q) (regularCenter S q)).compContinuousLinearMap
      (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm.toContinuousLinearMap)

@[simp] theorem physicalAlternating_apply (s : OriginalAlternatingCore S Ra)
    (q : ASDGeometry.Complement S.completion) (v : Fin r → TangentSpace (𝓡 4) q) :
    physicalAlternating S Ra s q v = (centerFrame S q).symm
      (s.val (Sum.inr q) (regularCenter S q)
        (fun j => (regularTangentEquiv S q (regularCenter S q)
          (regularCenter_mem S q)).symm (v j))) := rfl

/-- The literal ordered inclusion commutes with physical reconstruction. -/
theorem physicalTensor_orderedAlternating (s : OriginalAlternatingCore S Ra)
    (q : ASDGeometry.Complement S.completion) :
    physicalTensor S Ro (alternatingCoreToOrdered Ra Ro s) q =
      (physicalAlternating S Ra s q).toContinuousMultilinearMap := by
  ext v
  rfl

include Ro in
theorem physicalAlternating_nativeRead (s : OriginalAlternatingCore S Ra)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    originalNativeFrame S i z
      (physicalAlternating S Ra s (originalNativePoint S i z)
        (fun j => originalNativeTangent S i z (v j))) = s.val i z.val v := by
  have h := physicalTensor_nativeRead S Ro (alternatingCoreToOrdered Ra Ro s) i z v
  unfold nativeRead at h
  rw [physicalTensor_orderedAlternating] at h
  exact h

local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
  S.adjoint.fiberBundle

include Ro in
theorem physicalAlternating_smooth (s : OriginalAlternatingCore S Ra) :
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (physicalAlternating S Ra s q).toContinuousMultilinearMap) := by
  have he : (fun q => (physicalAlternating S Ra s q).toContinuousMultilinearMap) =
      physicalTensor S Ro (alternatingCoreToOrdered Ra Ro s) :=
    funext (fun q => (physicalTensor_orderedAlternating S Ra Ro s q).symm)
  rw [he]
  exact physicalTensor_smooth S Ro (alternatingCoreToOrdered Ra Ro s)

include Ro in
theorem physicalAlternating_orbifold_smooth (s : OriginalAlternatingCore S Ra) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r
      (fun q => (physicalAlternating S Ra s q).toContinuousMultilinearMap) := by
  have he : (fun q => (physicalAlternating S Ra s q).toContinuousMultilinearMap) =
      physicalTensor S Ro (alternatingCoreToOrdered Ra Ro s) :=
    funext (fun q => (physicalTensor_orderedAlternating S Ra Ro s q).symm)
  rw [he]
  exact physicalTensor_orbifold_smooth S Ro (alternatingCoreToOrdered Ra Ro s)

#print axioms physicalAlternating
#print axioms physicalTensor_orderedAlternating
#print axioms physicalAlternating_nativeRead
#print axioms physicalAlternating_smooth
#print axioms physicalAlternating_orbifold_smooth
end KnotHolonomy.P036OriginalNativePhysicalCore
