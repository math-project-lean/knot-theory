import P043RotationAlternatingCore

/-! The genuine alternating projection on native compact cores is linear.
This wrapper is independent of every geometric partial-copy construction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAlternatingLinear
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart→Type v) [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (Ro : NativeOrderedTensorData A V B 2)
  (Ra : NativeAlternatingTensorData A V B 2)

def linear :
    NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension 2 (V i)) Ro.toNativeLinearTransport →ₗ[ℝ]
    NativeCompactCore.Core A (fun i=>NativeAlternating A.dimension 2 (V i)) Ra.toNativeLinearTransport where
  toFun := P043RotationAlternatingCore.core A V B Ro Ra
  map_add' s t := by
    apply NativeCompactCore.ext
    intro i z
    exact map_add (P043AlternatingTwoProjection.continuousLinear (E:=A.Model) (V:=V i))
      (s.val i z) (t.val i z)
  map_smul' c s := by
    apply NativeCompactCore.ext
    intro i z
    exact map_smul (P043AlternatingTwoProjection.continuousLinear (E:=A.Model) (V:=V i)) c (s.val i z)

theorem read (s) (i : A.Chart) (z : A.Model) :
    (linear A V B Ro Ra s).val i z=P043AlternatingTwoProjection.project (s.val i z) := rfl

#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAlternatingLinear
