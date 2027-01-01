import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOutward
import KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalTangentInverse

/-! The original Levi-Civita derivative in the actual full-chart tangent
coordinates rho, proved from the same physical cover differential. All
statements concern original physical tangent fibers off axis; the coefficient
field itself is the proved smooth full-axis field. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaFull
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open CovariantSobolev
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCoreMatching
open BoundaryActualMixedColour BoundaryVectorFieldCoordinates BoundaryOutwardVectorCoordinates
open BoundaryLeviCivitaRegular BoundaryLeviCivitaOutward BoundaryPhysicalTangentInverse

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def fullVector (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle)
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) : E3 := rho S hS side c x (X (physicalPoint S side c x))

theorem fullVector_eq_outward (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    fullVector S hS side c X x = outwardVector S hS side c p X x := by
  rw [fullVector,rho_fixed_chart S hS side c p x hx ha,outwardVector_physical S hS side c p X x hx ha]
  rfl

theorem fullVector_eq_outward_eventually (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    fullVector S hS side c X =ᶠ[𝓝 x] outwardVector S hS side c p X := by
  filter_upwards [(regularDomain_open S hS side c).mem_nhds hx,
    (outward S hS side c p).domain_open.mem_nhds ha] with y hy ha'
  exact fullVector_eq_outward S hS side c p X y hy ha'

theorem fullVector_smoothAt (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ X) (physicalPoint S side c x)) :
    ContDiffAt ℝ ∞ (fullVector S hS side c X) x := by
  let p := physicalPoint S side c x
  have ha := outward_center S hS side c x hx
  exact (outwardVector_smoothAt S hS side c p X x hx ha hX).congr_of_eventuallyEq
    (fullVector_eq_outward_eventually S hS side c p X x hx ha)

/-- Exact primitive LC readback for the canonical inverse of the SAME
physical cover tangent. No coordinate transformation law is assumed. -/
theorem full_leviCivita_readback (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (Y X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ Y) (physicalPoint S side c x)) :
    rho S hS side c x (leviCivitaFormula (boundaryMetric S hS side) Y X (physicalPoint S side c x)) =
      fderiv ℝ (fun y => rho S hS side c y (Y (physicalPoint S side c y))) x
        (rho S hS side c x (X (physicalPoint S side c x))) +
      fullGamma S hS side c x (rho S hS side c x (X (physicalPoint S side c x)))
        (rho S hS side c x (Y (physicalPoint S side c x))) := by
  let p := physicalPoint S side c x
  have ha := outward_center S hS side c x hx
  have hYeq := fullVector_eq_outward_eventually S hS side c p Y x hx ha
  change fullVector S hS side c (leviCivitaFormula (boundaryMetric S hS side) Y X) x =
    fderiv ℝ (fullVector S hS side c Y) x (fullVector S hS side c X x) +
      fullGamma S hS side c x (fullVector S hS side c X x) (fullVector S hS side c Y x)
  rw [fullVector_eq_outward S hS side c p _ x hx ha,
    fullVector_eq_outward S hS side c p X x hx ha,
    hYeq.fderiv_eq,hYeq.eq_of_nhds]
  exact leviCivita_outward S hS side c p Y X x hx ha hY

#print axioms fullVector_smoothAt
#print axioms full_leviCivita_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaFull
