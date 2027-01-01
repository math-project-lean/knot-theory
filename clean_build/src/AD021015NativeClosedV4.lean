import AD021015AffineFactorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 200000
open CategoryTheory Convexity
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open AD01Reentry1013
variable {Y : Type} [TopologicalSpace Y]
theorem native_affine_closed (D : SC20Data) (C : AD01Data D) (A : NativeAtlasData Y) :
    AffineClosed (Y:=Y) (nativeSingular A) := by
  intro m k s hs v
  change nativeSmooth A (Opposite.op ⦋m⦌) s at hs
  change nativeSmooth A (Opposite.op ⦋k⦌) (originalAffineSingular s v)
  have h : nativeSmooth A (Opposite.op ⦋k⦌) (affineSingular s v) :=
    (C.native (Y:=Y) A).2.1 (m:=Opposite.op ⦋m⦌) (k:=Opposite.op ⦋k⦌) s v hs
  exact (congrArg (nativeSmooth A (Opposite.op ⦋k⦌)) (originalAffineSingular_eq s v)).mpr h
#print axioms native_affine_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
