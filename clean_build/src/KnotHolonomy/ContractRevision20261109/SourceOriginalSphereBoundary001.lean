import KnotHolonomy.ContractRevision20261109.SourceOriginalEquatorRetraction001

/-! The current literal rational sphere class has positive boundary in
the ORIGINAL manuscript e2-pole sphere-coordinate map. Every comparison
uses the same actual pair inclusions and the explicit cyclic homotopy. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalSphereBoundary001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open SourceSphereMembraneCycle001 SourceSphereHemisphereCover001 SourceSphereLocalRestriction001
open SourceSphereNorthRelativeClass001 SourceSphereMembraneGenerator001 SourceSphereEquatorGeometry001
open SourceOriginalRelativeRational001 SourceOriginalRationalCover001
open SourceSphereCyclicRotation001 SourceSphereCyclicPair001 SourceOriginalEquatorRetraction001

local instance : ContractibleSpace originalNorthComplement := spherePuncture_contractible standardNorthPoleZ
local instance : ContractibleSpace originalSouthComplement := spherePuncture_contractible (-standardNorthPoleZ)

def originalNorthExcisionQIso := rationalCoverExcisionIso originalNorthComplement originalSouthComplement
  isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ) 2

def originalSphereCoverBoundaryQIso := rationalCoverBoundaryIso originalNorthComplement originalSouthComplement
  isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)

def originalSphereCircleBoundaryQIso : (chainComplexQ TauCeti.Sphere2).homology 2 ≅ H1Object Circle :=
  originalSphereCoverBoundaryQIso ≪≫ originalEquatorH1Iso

theorem rotatedNorthClass_local :
    northRelativeMembraneClass ≫ TopPair.singularHomologyMap cyclicNorthPairMap rationalCoefficient 2 ≫
        originalNorthExcisionQIso.hom=
      sphereMembraneClass ≫ (originalSubsetPair originalNorthComplement).singularHomologyπ rationalCoefficient 2 := by
  have hE : TopPair.singularHomologyMap cyclicNorthPairMap rationalCoefficient 2 ≫
      originalNorthExcisionQIso.hom=
      northExcisionHomology ≫ TopPair.singularHomologyMap cyclicLocalPairMap rationalCoefficient 2 := by
    have h:=congrArg (fun f=>TopPair.singularHomologyMap f rationalCoefficient 2)
      cyclicNorthPairMap_excision
    simpa only [TopPair.singularHomologyMap_comp,originalNorthExcisionQIso,
      rationalCoverExcisionIso,asIso_hom,northExcisionHomology] using h
  have hNat : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom cyclicSphereMap)) rationalCoefficient 2 ≫
      (originalSubsetPair originalNorthComplement).singularHomologyπ rationalCoefficient 2=
      (spherePuncturedPair TauCeti.Sphere2.north).singularHomologyπ rationalCoefficient 2 ≫
        TopPair.singularHomologyMap cyclicLocalPairMap rationalCoefficient 2 :=
    TopPair.singularHomologyπ_naturality cyclicLocalPairMap rationalCoefficient 2
  rw [hE,←Category.assoc,northRelativeMembraneClass_actual_local]
  change (sphereMembraneClass ≫ (spherePuncturedPair TauCeti.Sphere2.north).singularHomologyπ
    rationalCoefficient 2) ≫ TopPair.singularHomologyMap cyclicLocalPairMap rationalCoefficient 2=_
  rw [Category.assoc,←hNat,←Category.assoc,cyclicSphereMap_membrane]

theorem sphereMembrane_original_cover_boundary :
    sphereMembraneClass ≫ originalSphereCoverBoundaryQIso.hom=
      loopClassMap sphereNorthRelativeLoop ≫ H1Functor.map (TopPair.Hom.snd cyclicNorthPairMap) := by
  let dQ:=(originalCoverIntersectionPair originalNorthComplement originalSouthComplement).singularHomologyδ
    rationalCoefficient 2 1 rfl
  have hδ : sphereNorthRelativePair.singularHomologyδ rationalCoefficient 2 1 rfl ≫
      H1Functor.map (TopPair.Hom.snd cyclicNorthPairMap)=
      TopPair.singularHomologyMap cyclicNorthPairMap rationalCoefficient 2 ≫ dQ :=
    TopPair.singularHomologyδ_naturality rationalCoefficient cyclicNorthPairMap 2 1 rfl
  change sphereMembraneClass ≫
    ((originalSubsetPair originalNorthComplement).singularHomologyπ rationalCoefficient 2 ≫
      originalNorthExcisionQIso.inv ≫ dQ)=_
  rw [←Category.assoc,←rotatedNorthClass_local]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [←hδ,←Category.assoc,northRelativeMembraneClass_boundary]

theorem originalNorthLoop_to_circle :
    loopClassMap sphereNorthRelativeLoop ≫ H1Functor.map (TopPair.Hom.snd cyclicNorthPairMap) ≫
      H1Functor.map (TopCat.ofHom originalEquatorRetraction)=loopClassMap positiveLoop := by
  change loopClassMap (sphereEquatorOpenLoop.map equatorToNorthPuncture.continuous) ≫ _ ≫ _=_
  rw [←loopClassMap_map,←positiveCircle_equator_class]
  have hf : TopCat.ofHom equatorCircleInclusion ≫ TopCat.ofHom equatorToNorthPuncture ≫
      TopPair.Hom.snd cyclicNorthPairMap ≫ TopCat.ofHom originalEquatorRetraction=𝟙 (TopCat.of Circle) :=
    congrArg TopCat.ofHom originalEquatorRetraction_comp_cyclic
  simp only [Category.assoc,←Functor.map_comp]
  rw [hf,CategoryTheory.Functor.map_id,Category.comp_id]

theorem sphereMembrane_original_positive_boundary :
    sphereMembraneClass ≫ originalSphereCircleBoundaryQIso.hom=loopClassMap positiveLoop := by
  change sphereMembraneClass ≫ (originalSphereCoverBoundaryQIso.hom ≫ originalEquatorH1Iso.hom)=_
  rw [←Category.assoc,sphereMembrane_original_cover_boundary,Category.assoc,originalEquatorH1Iso_hom]
  exact originalNorthLoop_to_circle

#print axioms sphereMembrane_original_positive_boundary
end KnotHolonomy.ContractRevision20261109.SourceOriginalSphereBoundary001
