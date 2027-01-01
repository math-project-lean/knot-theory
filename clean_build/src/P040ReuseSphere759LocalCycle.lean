import P040ReuseSphere759MembraneBoundary
import P040ReuseSphere759ActualRotation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
open KnotHolonomy.ContractRevision20261109
open SourceSphereMembraneCycle001 SourceFreeLoopMembrane SourceFreeLoopMembraneMap
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open Relative740 Rotation734 Equator736 Sphere754

def literalNorthCycle := relativeMembraneCycle actualNorthPair actualNorthMembrane
  (loopCycle actualRelativeLoop) actualNorthMembrane_relative_boundary

theorem literalNorthCycle_local :
    literalNorthCycle ≫ HomologicalComplex.cyclesMap
      (TopPair.singularChainComplexMap actualExcision rationalCoefficient) 2 =
    sphereMembraneCycle ≫ HomologicalComplex.cyclesMap (chainMap cyclicSphere) 2 ≫
      HomologicalComplex.cyclesMap (actualLocalPair.singularChainComplexπ rationalCoefficient) 2 := by
  apply (cancel_mono ((actualLocalPair.singularChainComplex rationalCoefficient).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc]
  change (relativeMembraneCycle actualNorthPair actualNorthMembrane (loopCycle actualRelativeLoop)
    actualNorthMembrane_relative_boundary ≫ _) ≫ _ = _
  rw [relativeMembraneCycle_iCycles,Category.assoc,actualExcision_chain_square,←Category.assoc]
  have hn : actualNorthMembrane ≫ (chainMap (ContinuousMap.subtypeVal originalNorthOpen)).f 2 =
      freeLoopMembrane (cyclicSphere.comp sphereNorthSquare)
        KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.standardNorthPoleZ := by
    rw [actualNorthMembrane,freeLoopMembrane_map]
    change freeLoopMembrane (cyclicSphere.comp sphereNorthSquare) (cyclicSphere TauCeti.Sphere2.north) = _
    rw [cyclicSphere_north]
  rw [hn]
  symm
  rw [Category.assoc,Category.assoc,HomologicalComplex.cyclesMap_i,
    ←Category.assoc (HomologicalComplex.cyclesMap (chainMap cyclicSphere) 2)]
  change sphereMembraneCycle ≫ (HomologicalComplex.cyclesMap (chainMap cyclicSphere) 2 ≫
    (chainComplexQ TauCeti.Sphere2).iCycles 2) ≫ _ = _
  rw [HomologicalComplex.cyclesMap_i]
  exact actualRotatedCycle_local_chain

/-- Literal north-relative class and actual rotated historical absolute class
have exactly the same original local H2 image. -/
theorem literalNorthClass_local :
    actualNorthRelativeClass ≫ TopPair.singularHomologyMap actualExcision rationalCoefficient 2 =
    sphereMembraneClass ≫ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom cyclicSphere)) rationalCoefficient 2 ≫
      actualLocalPair.singularHomologyπ rationalCoefficient 2 := by
  change (literalNorthCycle ≫ _) ≫ HomologicalComplex.homologyMap
      (TopPair.singularChainComplexMap actualExcision rationalCoefficient) 2 = _
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,literalNorthCycle_local]
  change (sphereMembraneCycle ≫ HomologicalComplex.cyclesMap (chainMap cyclicSphere) 2 ≫
    HomologicalComplex.cyclesMap (actualLocalPair.singularChainComplexπ rationalCoefficient) 2) ≫ _ = _
  rw [Category.assoc,Category.assoc,←HomologicalComplex.homologyπ_naturality,
    ←Category.assoc (HomologicalComplex.cyclesMap (chainMap cyclicSphere) 2)]
  change sphereMembraneCycle ≫ (HomologicalComplex.cyclesMap (chainMap cyclicSphere) 2 ≫
    (chainComplexQ TauCeti.Sphere2).homologyπ 2) ≫ _ = _
  rw [←HomologicalComplex.homologyπ_naturality]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
