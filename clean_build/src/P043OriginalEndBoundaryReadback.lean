import P037OriginalProductMetric

/-! The boundary of the literal original product end point is its actual
boundary coordinate at every positive time. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P043OriginalEndBoundaryReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open NativeProductEndSmoothOneForm NativeProductEndInverse
open PositiveWeightSupply
variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (side : Bool) (anchor : physicalEndOpen G side)

theorem boundary_product (p : KnotHolonomy.Family.KnotComplement.Complement
    (endKnot (K:=K) side)×Completion.PositiveTime) :
    endBoundary G side anchor (nativeProductEndPoint G side p)=p.1 :=
  congrArg Prod.fst (nativeProductEndParameter_point G side anchor p)

theorem product_mem (p : KnotHolonomy.Family.KnotComplement.Complement
    (endKnot (K:=K) side)×Completion.PositiveTime) :
    (nativeProductEndPoint G side p).val∈actualEndOpen G side :=
  ⟨(p.1.val,p.2),rfl⟩

#print axioms boundary_product
end KnotHolonomy.P043OriginalEndBoundaryReadback
