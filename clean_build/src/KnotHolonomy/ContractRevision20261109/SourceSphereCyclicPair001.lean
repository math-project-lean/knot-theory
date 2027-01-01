import KnotHolonomy.ContractRevision20261109.SourceSphereCyclicRotation001
import KnotHolonomy.ContractRevision20261109.SourceOriginalRationalCover001

/-! The actual cyclic rotation carries the current e0-pole pair to the
original manuscript e2-pole pair and commutes with the actual excision
inclusions. Its absolute rational H2 map is identity by the explicit homotopy. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceSphereCyclicPair001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open SourceSphereEquatorGeometry001 SourceSphereHemisphereCover001
open SourceSphereMembraneCycle001 SourceSphereLocalRestriction001 SourceSphereNorthRelativeClass001
open SourceSphereCyclicRotation001 SourceOriginalRelativeRational001 SourceOriginalRationalCover001

def cyclicSphereHomeomorph : TauCeti.Sphere2 ≃ₜ TauCeti.Sphere2 where
  toFun:=cyclicSphereMap
  invFun x:=cyclicSphereMap (cyclicSphereMap x)
  left_inv x:=by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv x:=by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun:=cyclicSphereMap.continuous
  continuous_invFun:=cyclicSphereMap.continuous.comp cyclicSphereMap.continuous

theorem cyclicSphereMap_north : cyclicSphereMap TauCeti.Sphere2.north=standardNorthPoleZ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [cyclicSphereMap,cyclicVector,TauCeti.Sphere2.north,
    standardNorthPoleZ,EuclideanSpace.basisFun_apply]

theorem cyclicSphereMap_south : cyclicSphereMap TauCeti.Sphere2.south= -standardNorthPoleZ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [cyclicSphereMap,cyclicVector,TauCeti.Sphere2.south,
    standardNorthPoleZ,EuclideanSpace.basisFun_apply]

abbrev originalNorthComplement : Set TauCeti.Sphere2 := {standardNorthPoleZ}ᶜ
abbrev originalSouthComplement : Set TauCeti.Sphere2 := {-standardNorthPoleZ}ᶜ

theorem cyclicSphereMap_maps_north : MapsTo cyclicSphereMap sphereNorthOpen originalSouthComplement := by
  intro x hx
  change cyclicSphereMap x≠ -standardNorthPoleZ
  intro h
  exact hx (cyclicSphereHomeomorph.injective (h.trans cyclicSphereMap_south.symm))

theorem cyclicSphereMap_maps_south : MapsTo cyclicSphereMap sphereSouthOpen originalNorthComplement := by
  intro x hx
  change cyclicSphereMap x≠standardNorthPoleZ
  intro h
  exact hx (cyclicSphereHomeomorph.injective (h.trans cyclicSphereMap_north.symm))

def cyclicNorthPairMap : sphereNorthRelativePair ⟶
    originalCoverIntersectionPair originalNorthComplement originalSouthComplement :=
  TopPair.interPairMap (TopCat.ofHom cyclicSphereMap)
    cyclicSphereMap_maps_north cyclicSphereMap_maps_south

def cyclicLocalPairMap : spherePuncturedPair TauCeti.Sphere2.north ⟶
    originalSubsetPair originalNorthComplement :=
  TopPair.ofSubsetMap (TopCat.ofHom cyclicSphereMap) cyclicSphereMap_maps_south

theorem cyclicNorthPairMap_excision :
    cyclicNorthPairMap ≫ rationalCoverExcisionMap originalNorthComplement originalSouthComplement=
      northExcisionPairMap ≫ cyclicLocalPairMap :=
  TopPair.interPairMap_comp_excisionMap (TopCat.ofHom cyclicSphereMap)
    cyclicSphereMap_maps_north cyclicSphereMap_maps_south

theorem cyclicSphereMap_rational_H2 :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom cyclicSphereMap)) rationalCoefficient 2=
      𝟙 ((chainComplexQ TauCeti.Sphere2).homology 2) := by
  have h:=TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C:=ModuleCat ℚ) (X:=TopCat.of TauCeti.Sphere2) (Y:=TopCat.of TauCeti.Sphere2)
    (f:=TopCat.ofHom cyclicSphereMap) (g:=𝟙 (TopCat.of TauCeti.Sphere2))
    cyclicSphereHomotopy.symm rationalCoefficient 2
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom cyclicSphereMap)) rationalCoefficient 2=
    SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of TauCeti.Sphere2))) rationalCoefficient 2 at h
  rw [CategoryTheory.Functor.map_id,SSet.homologyMap_id] at h
  exact h

theorem cyclicSphereMap_membrane :
    sphereMembraneClass ≫ SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom cyclicSphereMap)) rationalCoefficient 2=sphereMembraneClass := by
  rw [cyclicSphereMap_rational_H2,Category.comp_id]

#print axioms cyclicNorthPairMap_excision
#print axioms cyclicSphereMap_membrane
end KnotHolonomy.ContractRevision20261109.SourceSphereCyclicPair001
