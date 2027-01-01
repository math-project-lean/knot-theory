import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ArchiveWidthSmoothConsumer
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
open HomologicalComplex Homotopy
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.Topology.SingularLoopClass
open CurrentSphereGeometry CurrentSphereCycle
def positiveRationalSphereCycle := sphereMembraneCycle.hom (ULift.up (1:ℚ))
theorem positiveRationalSphereCycle_class :
    ((chainComplexQ Sphere2).homologyπ 2).hom positiveRationalSphereCycle = currentPositiveSphereGenerator := rfl
#print axioms positiveRationalSphereCycle_class
open KnotHolonomy.Topology.SingularLoopNaturality
/-- Mathlib's chain homotopy uses f=dh+hd+g. Negating its component gives
the oriented geometric prism whose boundary is terminal minus initial. -/
def positiveSpherePrism {Y : Type} [TopologicalSpace Y] {f g : C(Sphere2,Y)} (H : f.Homotopy g) :=
  let Q : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let h : _root_.Homotopy (chainMap f) (chainMap g) := Q.singularChainComplexFunctorObjMap rationalCoefficient
  show (chainComplexQ Y).X 3 from -((h.hom 2 3).hom (((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle))
theorem positiveSpherePrism_boundary {Y : Type} [TopologicalSpace Y] {f g : C(Sphere2,Y)} (H : f.Homotopy g) :
    let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
    ((chainComplexQ Y).d 3 2).hom (positiveSpherePrism H) =
      ((chainMap g).f 2).hom c - ((chainMap f).f 2).hom c := by
  let S := chainComplexQ Sphere2
  let T := chainComplexQ Y
  let c := (S.iCycles 2).hom positiveRationalSphereCycle
  let Q : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let h : _root_.Homotopy (chainMap f) (chainMap g) := Q.singularChainComplexFunctorObjMap rationalCoefficient
  have z : (S.d 2 1).hom c = 0 := ConcreteCategory.congr_hom (S.iCycles_d 2 1) _
  have hh := h.comm 2
  rw [dNext_succ_chainComplex,prevD_chainComplex] at hh
  have e := ConcreteCategory.congr_hom hh c
  change ((chainMap f).f 2).hom c = (h.hom 1 2).hom ((S.d 2 1).hom c) + (T.d 3 2).hom ((h.hom 2 3).hom c) + ((chainMap g).f 2).hom c at e
  rw [z,map_zero] at e
  change (T.d 3 2).hom (-((h.hom 2 3).hom c)) = ((chainMap g).f 2).hom c - ((chainMap f).f 2).hom c
  rw [map_neg,e]; abel
#print axioms positiveSpherePrism_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
