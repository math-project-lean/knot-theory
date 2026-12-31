import KnotHolonomy.ProofExecution20261018.Task0302PolygonCircle
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-! The new literal exp((2*pi*t)*I) circle is compared with the original
positive Circle loop in the exact north-equator plane. Its actual punctured
H1 image equals the actual connecting image of the independently defined
northPlanePositiveLocalZ. No desired B image defines a generator here.
No signed triangle boundary, local degree, four Gauss values or Contract is proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ProofExecution20261018.Task0302.NorthPlanePositiveCircle
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczCircle IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveLoop_apply)
open DifferentialGeometry.Topology
open PolygonCircle

/-- The actual original complex-to-north-equator map, without a reflection or new basis. -/
def northPlaneComplexMap : C(ℂ, NorthEquatorPlaneZ) :=
  ⟨complexNorthEquatorIsometryZ, complexNorthEquatorIsometryZ.continuous⟩

/-- Injectivity and the original zero image produce the actual puncture pair map. -/
theorem northPlaneComplexMap_mapsTo_punctures :
    MapsTo northPlaneComplexMap ({0}ᶜ : Set ℂ) ({0}ᶜ : Set NorthEquatorPlaneZ) := by
  intro z hz
  change z ≠ 0 at hz
  change complexNorthEquatorIsometryZ z ≠ 0
  intro h
  apply hz
  apply complexNorthEquatorIsometryZ.injective
  simpa only [map_zero] using h

/-- Restrict the actual map to the actual original point complements. -/
def northPlanePunctureMap : C(PuncturedComplex, ({0}ᶜ : Set NorthEquatorPlaneZ)) :=
  singularPairRestriction northPlaneComplexMap northPlaneComplexMap_mapsTo_punctures

/-- Exact original clock comparison: the new literal complex circle is the
original positive Circle loop, followed by the original equator map and unit-radius inclusion. -/
theorem northPlanePunctureMap_positiveCircle_apply (t : unitInterval) :
    northPlanePunctureMap (positiveCircleLoop t) =
      (puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).invFun
        (northEquatorCircleHomeomorphZ (positiveLoop t)) := by
  apply Subtype.ext
  rw [puncturedSpaceSphereHomotopyEquiv_inv_apply]
  change complexNorthEquatorIsometryZ
      (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) =
    complexNorthEquatorIsometryZ ((Circle.exp (2 * Real.pi * (t : ℝ)) : Circle) : ℂ)
  rw [Circle.coe_exp]

private theorem actualLoopClass_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    integralSingularHomologyMap 1 f (loopClassZ γ) = loopClassZ (γ.map f.continuous) := by
  change ((HnFunctorZ 1).map (TopCat.ofHom f)).hom (loopClassZ γ) = _
  exact loopClassZ_map f γ

private theorem sameParamLoopClassZ {X : Type} [TopologicalSpace X] {a b : X}
    (α : Path a a) (β : Path b b) (h : ∀ t, α t = β t) :
    loopClassZ α = loopClassZ β := by
  have hs : pathSimplex α = pathSimplex β := by
    unfold pathSimplex
    apply congrArg singularSimplex
    apply ContinuousMap.ext
    intro t
    exact h (oneSimplexHomeomorph t)
  have hc : pathChainZ α = pathChainZ β := by simp only [pathChainZ, hs]
  have hcy : loopCycleZ α = loopCycleZ β := by
    apply (cancel_mono ((chainComplexZ X).iCycles 1)).1
    simpa only [loopCycleZ_iCycles] using hc
  change (loopCycleZ α ≫ (chainComplexZ X).homologyπ 1).hom (ULift.up (1 : ℤ)) =
    (loopCycleZ β ≫ (chainComplexZ X).homologyπ 1).hom (ULift.up (1 : ℤ))
  exact congrArg
    (fun f : integerCoefficient.{0} ⟶ (chainComplexZ X).cycles 1 =>
      (f ≫ (chainComplexZ X).homologyπ 1).hom (ULift.up (1 : ℤ))) hcy

/-- The actual H1 image is the inverse-radial image of the original equatorial
positive-loop class. Both maps are the original induced singular homology maps. -/
theorem northPlanePunctureMap_positiveCircle_H1_eq_radial_inverse :
    integralSingularHomologyMap 1 northPlanePunctureMap (loopClassZ positiveCircleLoop) =
      (integralPuncturedSpaceSphereHomologyEquiv NorthEquatorPlaneZ 1).symm
        (integralSingularHomologyMap 1 (toContinuousMap northEquatorCircleHomeomorphZ)
          (loopClassZ positiveLoop)) := by
  change integralSingularHomologyMap 1 northPlanePunctureMap (loopClassZ positiveCircleLoop) =
    integralSingularHomologyMap 1 (puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).invFun
      (integralSingularHomologyMap 1 (toContinuousMap northEquatorCircleHomeomorphZ)
        (loopClassZ positiveLoop))
  simp only [actualLoopClass_map]
  apply sameParamLoopClassZ
  intro t
  exact northPlanePunctureMap_positiveCircle_apply t

/-- The original downstream north-plane boundary coordinates send this actual
new-circle H1 image to 1, using the original positive-circle coordinate theorem. -/
theorem northPlanePunctureMap_positiveCircle_original_coordinate :
    circleH1CoordinatesZ
      (homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv
        (integralPuncturedSpaceSphereHomologyEquiv NorthEquatorPlaneZ 1
          (integralSingularHomologyMap 1 northPlanePunctureMap
            (loopClassZ positiveCircleLoop)))) = 1 := by
  rw [northPlanePunctureMap_positiveCircle_H1_eq_radial_inverse]
  let R := integralPuncturedSpaceSphereHomologyEquiv NorthEquatorPlaneZ 1
  let E := homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv
  change circleH1CoordinatesZ (E (R (R.symm (E.symm (loopClassZ positiveLoop))))) = 1
  rw [R.apply_symm_apply, E.apply_symm_apply, circleH1CoordinatesZ_positive]

/-- The independently fixed original local class has the same boundary
coordinate under its actual connecting map, in the original delta/radial/h order. -/
theorem northPlanePositiveLocal_boundary_original_coordinate :
    circleH1CoordinatesZ
      (homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv
        (integralPuncturedSpaceSphereHomologyEquiv NorthEquatorPlaneZ 1
          (integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
            northPlanePositiveLocalZ))) = 1 := by
  change northPlaneLocalCoordinatesZ northPlanePositiveLocalZ = 1
  exact northPlaneLocalCoordinatesZ_positive

/-- Actual H1 equality with the original delta image of the independently
normalized north-plane positive local class. No B class is defined as a generator. -/
theorem northPlanePunctureMap_positiveCircle_H1_eq_positiveLocal_boundary :
    integralSingularHomologyMap 1 northPlanePunctureMap (loopClassZ positiveCircleLoop) =
      integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ) northPlanePositiveLocalZ := by
  let E := (integralPuncturedSpaceSphereHomologyEquiv NorthEquatorPlaneZ 1).trans
    ((homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv).trans
      circleH1CoordinatesZ)
  apply E.injective
  exact northPlanePunctureMap_positiveCircle_original_coordinate.trans
    northPlanePositiveLocal_boundary_original_coordinate.symm

#check northPlaneComplexMap
#check northPlaneComplexMap_mapsTo_punctures
#check northPlanePunctureMap
#check northPlanePunctureMap_positiveCircle_apply
#check northPlanePunctureMap_positiveCircle_H1_eq_radial_inverse
#check northPlanePunctureMap_positiveCircle_original_coordinate
#check northPlanePositiveLocal_boundary_original_coordinate
#check northPlanePunctureMap_positiveCircle_H1_eq_positiveLocal_boundary
#print axioms northPlaneComplexMap
#print axioms northPlaneComplexMap_mapsTo_punctures
#print axioms northPlanePunctureMap
#print axioms northPlanePunctureMap_positiveCircle_apply
#print axioms northPlanePunctureMap_positiveCircle_H1_eq_radial_inverse
#print axioms northPlanePunctureMap_positiveCircle_original_coordinate
#print axioms northPlanePositiveLocal_boundary_original_coordinate
#print axioms northPlanePunctureMap_positiveCircle_H1_eq_positiveLocal_boundary
#print northPlanePunctureMap_positiveCircle_H1_eq_radial_inverse
#print northPlanePunctureMap_positiveCircle_H1_eq_positiveLocal_boundary
end KnotHolonomy.ProofExecution20261018.Task0302.NorthPlanePositiveCircle
