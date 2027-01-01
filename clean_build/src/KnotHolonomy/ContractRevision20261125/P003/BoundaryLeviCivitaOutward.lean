import KnotHolonomy.ContractRevision20261125.P003.BoundaryOutwardVectorCoordinates
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaRegular

/-! Original Levi-Civita readback in an actual full chart through its
actual outward arrow. The physical connection and tangent fields remain
the originals; all full-chart Christoffel values are the smooth inverse-Gram
formula of the metric constructed from the same hS. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOutward
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open CovariantSobolev
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCoreMatching
open BoundaryActualMixedColour BoundaryVectorFieldCoordinates BoundaryOutwardVectorCoordinates
open BoundaryLeviCivitaRegular

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def fullGamma (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  BoundaryNativeChristoffel.christoffel (BoundaryActualAtlas.atlas S hS side)
    (BoundaryActualMetric.metric S hS side) (.inl c) x

theorem outward_point_source (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    physicalPoint S side c x ∈ (regularChart _ p).source := by
  rw [← outward_points S hS side c p x hx ha]
  exact (regularChart _ p).map_target ((outward S hS side c p).mapsTo ha)

theorem outward_point_chart (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain) :
    (outward S hS side c p).toFun x = regularChart _ p (physicalPoint S side c x) := by
  rw [← outward_points S hS side c p x hx ha]
  exact ((regularChart _ p).right_inv ((outward S hS side c p).mapsTo ha)).symm

theorem leviCivita_outward (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (c : Circle)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (Y X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (x : E3) (hx : x ∈ regularDomain S hS side c)
    (ha : x ∈ (outward S hS side c p).domain)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ Y) (physicalPoint S side c x)) :
    outwardVector S hS side c p (leviCivitaFormula (boundaryMetric S hS side) Y X) x =
      fderiv ℝ (outwardVector S hS side c p Y) x (outwardVector S hS side c p X x) +
        fullGamma S hS side c x (outwardVector S hS side c p X x)
          (outwardVector S hS side c p Y x) := by
  let a := outward S hS side c p
  have hPhi : ContDiffAt ℝ 2 a.toFun x :=
    (a.localDiffeomorph x ha).contMDiffAt.contDiffAt.of_le (by simp)
  have hYs : DifferentiableAt ℝ (outwardVector S hS side c p Y) x :=
    (outwardVector_smoothAt S hS side c p Y x hx ha hY).differentiableAt (by simp)
  have hYt : DifferentiableAt ℝ (chartVector p Y) (a.toFun x) := by
    apply (chartVector_contDiffAt _ p Y _ (a.mapsTo ha) ?_).differentiableAt (by simp)
    rw [outward_points S hS side c p x hx ha]
    exact hY
  have hGamma (v w : E3) : fderiv ℝ a.toFun x (fullGamma S hS side c x v w) =
      fderiv ℝ (fderiv ℝ a.toFun) x v w +
        regularGamma S hS side p (a.toFun x) (fderiv ℝ a.toFun x v) (fderiv ℝ a.toFun x w) :=
    BoundaryNativeChristoffelCovariance.christoffel_arrow
      (BoundaryActualAtlas.atlas S hS side) (BoundaryActualMetric.metric S hS side)
      (.outward c p) x ha v w
  have ht := BoundaryLeviCivitaCoordinate.covariant_vector_transform a.toFun
    (outwardVector S hS side c p Y) (chartVector p Y) x
    (fullGamma S hS side c x) (regularGamma S hS side p (a.toFun x))
    hPhi hYs hYt (outwardVector_push_eventually S hS side c p Y x ha) hGamma
    (outwardVector S hS side c p X x)
  rw [outwardVector_push S hS side c p X x ha,regularGamma_apply] at ht
  have hread := leviCivita_fixed_chart S hS side p (physicalPoint S side c x) Y X
    (outward_point_source S hS side c p x hx ha) hY
  rw [← outward_point_chart S hS side c p x hx ha] at hread
  have hi : Injective (fderiv ℝ a.toFun x) := by
    rw [← arrowDerivative_fderiv a x ha]
    exact (arrowDerivative a x).injective
  apply hi
  rw [outwardVector_push S hS side c p _ x ha]
  exact hread.trans ht.symm

#print axioms leviCivita_outward

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOutward
