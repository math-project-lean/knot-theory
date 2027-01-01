import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22FilledHomeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01FullCapDeckConstraints
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PhysicalPositiveDeck
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
abbrev originalFullBoundary := Function.Pullback (fun e => (capBranchedProjection x d n e).val) (fun q : Metric.sphere (0:EuclideanSpace ℝ (Fin 4)) 1 => q.val)
abbrev originalRegularBoundary := Function.Pullback (fun e : originalFullBoundary x d n => e.val.2) (fun q : Complement d.representative => q.val)
def actualBoundaryRestriction : ActualFilledPuncturedBoundary x d n ≃ₜ originalRegularBoundary x d n where
  toFun e := ⟨(⟨(e.val.1,e.val.2.val),congrArg Subtype.val e.property⟩,e.val.2),rfl⟩
  invFun e := ⟨(e.val.1.val.1,e.val.2),Subtype.ext (e.val.1.property.trans (congrArg Subtype.val e.property))⟩
  left_inv _ := rfl
  right_inv e := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl e.property.symm)) rfl)
  continuous_toFun := ((((continuous_fst.comp continuous_subtype_val).prodMk (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((continuous_fst.comp continuous_subtype_val).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
def originalRegularGG24 := (actualFilledBoundaryHomeomorph x d n).trans (actualBoundaryRestriction x d n)
theorem originalRegularGG24_cap (e : ActualBoundaryCover x d n) :
    (originalRegularGG24 x d n e).val.1.val.1=capCoverInclusion x d n e.val.1 := rfl
theorem originalRegularGG24_base (e : ActualBoundaryCover x d n) :
    (originalRegularGG24 x d n e).val.1.val.2=e.val.2.val := rfl
#print axioms originalRegularGG24
#check sourceCap_sphere_intersection
#check sourceCap_exact_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
