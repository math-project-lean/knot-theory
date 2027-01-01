import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreMatching
import KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldCoordinates

/-! Smooth tangent-field coordinates on an actual full chart, computed
through an actual outward arrow to a fixed retained regular chart. The
inverse derivative belongs to that same original arrow. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOutwardVectorCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open CovariantSobolev
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCoreMatching
open BoundaryActualMixedColour BoundaryVectorFieldCoordinates BoundaryActualCoreRecovery

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem arrowDerivative_fderiv {R : Representative} {N : ℕ} (a : ActualArrow R N)
    (x : E3) (hx : x ∈ a.domain) :
    (arrowDerivative a x).toContinuousLinearMap = fderiv ℝ a.toFun x := by
  rw [arrowDerivative_eq a x hx,fderivWithin_of_isOpen a.domain_open hx]

theorem arrowInverse_smoothAt {R : Representative} {N : ℕ} (a : ActualArrow R N)
    (x : E3) (hx : x ∈ a.domain) :
    ContDiffAt ℝ ∞ (fun y => (arrowDerivative a y).symm.toContinuousLinearMap) x := by
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ a.toFun y) x :=
    ((arrow_contDiffOn a).fderiv_of_isOpen a.domain_open (by simp)).contDiffAt
      (a.domain_open.mem_nhds hx)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ a.toFun x) := by
    rw [← arrowDerivative_fderiv a x hx]
    exact contDiffAt_map_inverse (arrowDerivative a x)
  apply (hi.comp x hd).congr_of_eventuallyEq
  filter_upwards [a.domain_open.mem_nhds hx] with y hy
  dsimp only [Function.comp_apply]
  rw [← arrowDerivative_fderiv a y hy,ContinuousLinearMap.inverse_equiv]

def outwardVector (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) : E3 :=
  (arrowDerivative (outward S hS side c p) x).symm
    (chartVector p X ((outward S hS side c p).toFun x))

theorem outwardVector_push (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (ha : x ∈ (outward S hS side c p).domain) :
    fderiv ℝ (outward S hS side c p).toFun x (outwardVector S hS side c p X x) =
      chartVector p X ((outward S hS side c p).toFun x) := by
  rw [← arrowDerivative_fderiv _ x ha]
  exact (arrowDerivative (outward S hS side c p) x).apply_symm_apply _

theorem outwardVector_push_eventually (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (ha : x ∈ (outward S hS side c p).domain) :
    (fun y => chartVector p X ((outward S hS side c p).toFun y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (outward S hS side c p).toFun y
        (outwardVector S hS side c p X y)) := by
  filter_upwards [(outward S hS side c p).domain_open.mem_nhds ha] with y hy
  exact (outwardVector_push S hS side c p X y hy).symm

theorem outwardVector_smoothAt (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ X) (physicalPoint S side c x)) :
    ContDiffAt ℝ ∞ (outwardVector S hS side c p X) x := by
  let a := outward S hS side c p
  have ht : a.toFun x ∈ (regularChart _ p).target := a.mapsTo ha
  have hC : ContDiffAt ℝ ∞ (chartVector p X) (a.toFun x) := by
    apply chartVector_contDiffAt _ p X _ ht
    rw [outward_points S hS side c p x hx ha]
    exact hX
  have hF : ContDiffAt ℝ ∞ a.toFun x := (a.localDiffeomorph x ha).contMDiffAt.contDiffAt
  exact (arrowInverse_smoothAt a x ha).clm_apply (hC.comp x hF)

theorem outwardVector_physical (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    outwardVector S hS side c p X x =
      (arrowDerivative (outward S hS side c p) x).symm
        (chartForward _ p (fieldTotal _ X (physicalPoint S side c x))) := by
  unfold outwardVector
  rw [chartVector_eq_forward,outward_points S hS side c p x hx ha]

#print axioms arrowInverse_smoothAt
#print axioms outwardVector_smoothAt

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOutwardVectorCoordinates
