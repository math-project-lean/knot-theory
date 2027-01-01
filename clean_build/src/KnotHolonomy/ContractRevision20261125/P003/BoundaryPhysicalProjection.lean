import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMixedColour

/-! A lift of an original complement point through a full chart is necessarily
off axis, and its actual physical projection is that same complement point.
No coarse-axis physical fiber is assigned. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open BoundaryI01Atlas BoundaryActualChartSelection BoundaryActualMixedColour

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem full_preimage_regular (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle) (x : E3)
    (hx : x ∈ nativeDomain S hS side c)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hproj : fullProjection (ASDGeometry.endKnot (K := K) side) n c x = q.val) :
    x ∈ regularDomain S hS side c := by
  refine ⟨hx,?_⟩
  intro hz
  have ha : fullProjection (ASDGeometry.endKnot (K := K) side) n c x =
      ASDGeometry.endKnot (K := K) side ((fullChart c).symm x).1 := by
    simp only [fullProjection,fullChart_symm_apply,tubeSourceCover,hz,
      normalCover_zero,tubeMap_zero]
  exact q.property ⟨_,ha.symm.trans hproj⟩

theorem full_preimage_point (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle) (x : E3)
    (hx : x ∈ nativeDomain S hS side c)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hproj : fullProjection (ASDGeometry.endKnot (K := K) side) n c x = q.val) :
    physicalPoint S side c x = q := by
  apply Subtype.ext
  exact (physicalPoint_coe S hS side c (full_preimage_regular S hS side c x hx q hproj)).trans hproj

theorem regular_preimage_point (R : Representative) (p q : Complement R) (x : E3)
    (hproj : regularProjection R p x = q.val) : (regularChart R p).symm x = q :=
  Subtype.ext hproj

#print axioms full_preimage_regular
#print axioms full_preimage_point

end KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalProjection
