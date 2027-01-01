import KnotHolonomy.ContractRevision20261109.SourceSpherePositiveChart001
import KnotHolonomy.ContractRevision20261109.SourceSphereNorthRelativeClass001
import KnotHolonomy.ContractRevision20261109.SourceSphereMembraneGenerator001

/-! Independent local normalization: the actual complex pair boundary
inverse sends the literal positive unit-circle loop to its local class.
The original north-minus-south sphere membrane maps to precisely that
class in the explicit positive stereographic chart. No equality or sign
of the sphere class is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceSpherePositiveLocalClass001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open SourceSphereMembraneCycle001 SourceSphereLocalRestriction001
open SourceSphereHemisphereCover001 SourceSphereEquatorGeometry001
open SourceSphereMembraneGenerator001 SourceSphereNorthRelativeClass001
open SourceSpherePositiveChart001 SourceContractiblePairBoundary SourcePuncturedComplexRadial

theorem northPositiveChart_puncture (p:sphereNorthOpen) :
    p.val∈sphereSouthOpen ↔ northPositiveChart p∈({0}ᶜ:Set ℂ) := by
  change p.val≠TauCeti.Sphere2.north ↔ northPositiveChart p≠0
  rw [←northPositiveChart_north,northPositiveChart.injective.ne_iff]
  apply not_congr
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · exact congrArg Subtype.val

def northPositivePairIso : sphereNorthRelativePair ≅ complexPuncturedPair :=
  TopPair.ofSubsetIso northPositiveChart northPositiveChart_puncture

def northPositiveRelativeHomologyIso :
    sphereNorthRelativePair.singularHomology rationalCoefficient 2 ≅
      complexPuncturedPair.singularHomology rationalCoefficient 2 where
  hom:=TopPair.singularHomologyMap northPositivePairIso.hom rationalCoefficient 2
  inv:=TopPair.singularHomologyMap northPositivePairIso.inv rationalCoefficient 2
  hom_inv_id:=by rw [←TopPair.singularHomologyMap_comp,Iso.hom_inv_id,TopPair.singularHomologyMap_id]
  inv_hom_id:=by rw [←TopPair.singularHomologyMap_comp,Iso.inv_hom_id,TopPair.singularHomologyMap_id]

def northPunctureChart : C(sphereNorthRelativePair.snd,complexPuncturedPair.snd) :=
  (TopPair.Hom.snd northPositivePairIso.hom).hom

theorem northPunctureChart_equator :
    northPunctureChart.comp (equatorToNorthPuncture.comp equatorCircleInclusion)=unitCircleInclusion := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact northPositiveChart_circle z

theorem northRelativeLoop_chart :
    loopClassMap sphereNorthRelativeLoop ≫ H1Functor.map (TopCat.ofHom northPunctureChart)=
      loopClassMap positiveLoop ≫ H1Functor.map (TopCat.ofHom unitCircleInclusion) := by
  change loopClassMap (sphereEquatorOpenLoop.map equatorToNorthPuncture.continuous) ≫ _ = _
  rw [←loopClassMap_map,←positiveCircle_equator_class]
  have hf:TopCat.ofHom equatorCircleInclusion ≫ TopCat.ofHom equatorToNorthPuncture ≫
      TopCat.ofHom northPunctureChart=TopCat.ofHom unitCircleInclusion :=
    congrArg TopCat.ofHom northPunctureChart_equator
  simp only [Category.assoc,←Functor.map_comp]
  rw [hf]

def positiveComplexLocalClass : rationalCoefficient ⟶
    complexPuncturedPair.singularHomology rationalCoefficient 2 :=
  (loopClassMap positiveLoop ≫ H1Functor.map (TopCat.ofHom unitCircleInclusion)) ≫
    (complexBoundaryTwoIso rationalCoefficient).inv

theorem positiveComplexLocalClass_boundary :
    positiveComplexLocalClass ≫ (complexBoundaryTwoIso rationalCoefficient).hom=
      loopClassMap positiveLoop ≫ H1Functor.map (TopCat.ofHom unitCircleInclusion) := by
  simp [positiveComplexLocalClass]

theorem northRelativeMembraneClass_positive_chart :
    northRelativeMembraneClass ≫ northPositiveRelativeHomologyIso.hom=positiveComplexLocalClass := by
  apply (cancel_mono (complexBoundaryTwoIso rationalCoefficient).hom).mp
  have hn:=TopPair.singularHomologyδ_naturality rationalCoefficient northPositivePairIso.hom 2 1 rfl
  calc
    _ = northRelativeMembraneClass ≫
        (TopPair.singularHomologyMap northPositivePairIso.hom rationalCoefficient 2 ≫
          complexPuncturedPair.singularHomologyδ rationalCoefficient 2 1 rfl) :=
      Category.assoc _ _ _
    _ = northRelativeMembraneClass ≫
        (sphereNorthRelativePair.singularHomologyδ rationalCoefficient 2 1 rfl ≫
          H1Functor.map (TopCat.ofHom northPunctureChart)) :=
      congrArg (fun f=>northRelativeMembraneClass ≫ f) hn.symm
    _ = (northRelativeMembraneClass ≫
        sphereNorthRelativePair.singularHomologyδ rationalCoefficient 2 1 rfl) ≫
          H1Functor.map (TopCat.ofHom northPunctureChart) := (Category.assoc _ _ _).symm
    _ = loopClassMap sphereNorthRelativeLoop ≫
          H1Functor.map (TopCat.ofHom northPunctureChart) := by rw [northRelativeMembraneClass_boundary]
    _ = loopClassMap positiveLoop ≫ H1Functor.map (TopCat.ofHom unitCircleInclusion) :=
      northRelativeLoop_chart
    _ = _ := positiveComplexLocalClass_boundary.symm

def northLocalPositiveCoordinateIso :
    (spherePuncturedPair TauCeti.Sphere2.north).singularHomology rationalCoefficient 2 ≅
      complexPuncturedPair.singularHomology rationalCoefficient 2 :=
  northExcisionHomologyIso.symm ≪≫ northPositiveRelativeHomologyIso

theorem sphereMembraneLocalClass_positive_chart :
    sphereMembraneLocalClass TauCeti.Sphere2.north ≫ northLocalPositiveCoordinateIso.hom=
      positiveComplexLocalClass := by
  change sphereMembraneLocalClass TauCeti.Sphere2.north ≫
    (northExcisionHomologyIso.inv ≫ northPositiveRelativeHomologyIso.hom)=_
  rw [←Category.assoc,sphereMembraneLocalClass_to_north_relative,northRelativeMembraneClass_positive_chart]

theorem positiveComplexLocalClass_isIso : IsIso positiveComplexLocalClass := by
  rw [←sphereMembraneLocalClass_positive_chart]
  letI:=sphereMembraneLocalClass_isIso TauCeti.Sphere2.north
  infer_instance

def northNormalizedSphereClass : rationalCoefficient ⟶
    (chainComplexQ TauCeti.Sphere2).homology 2 :=
  (positiveComplexLocalClass ≫ northLocalPositiveCoordinateIso.inv) ≫
    (sphereLocalRestrictionIso TauCeti.Sphere2.north).inv

theorem originalSphereMembrane_eq_positive_normalized :
    sphereMembraneClass=northNormalizedSphereClass := by
  rw [northNormalizedSphereClass,←sphereMembraneLocalClass_positive_chart]
  change sphereMembraneClass=
    (((sphereMembraneClass ≫ (sphereLocalRestrictionIso TauCeti.Sphere2.north).hom) ≫
      northLocalPositiveCoordinateIso.hom) ≫ northLocalPositiveCoordinateIso.inv) ≫
        (sphereLocalRestrictionIso TauCeti.Sphere2.north).inv
  simp

#print axioms sphereMembraneLocalClass_positive_chart
#print axioms originalSphereMembrane_eq_positive_normalized
end KnotHolonomy.ContractRevision20261109.SourceSpherePositiveLocalClass001
