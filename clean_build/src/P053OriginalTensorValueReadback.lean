import P053OriginalPhysicalTensor

/-! Pointwise reading of the same original compact-core tensor.
The equality transports every original tangent slot; it introduces no
independent product section or extra geometric premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace P053.OriginalTensorValueReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

theorem value_apply {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : Complement S.completion) (hp : originalNativePoint S i zi = p)
    (v : Fin q → NativeE 4) :
    OriginalPhysicalTensor.value S hS a p v =
      OriginalPhysicalTensor.colour S i zi
        (a.val i zi.val (fun j => (originalNativeTangentEquiv S hS i zi).symm (v j))) := by
  rw [← hp, OriginalPhysicalTensor.value_readback S hS a i zi]
  rfl

#print axioms value_apply
end P053.OriginalTensorValueReadback
