import P040ReuseRelative740OriginalPair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory AlgebraicTopology Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative740
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261109
open SourceSphereMembraneCycle001 SourceFreeLoopMembrane SourceFreeLoopMembraneMap
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open Rotation734 Equator736
abbrev actualLocalPair : TopPair := TopPair.ofSubset (X:=TopCat.of TauCeti.Sphere2) originalSouthOpen

def actualExcision : actualNorthPair ⟶ actualLocalPair :=
  TopPair.excisionMap (X:=TopCat.of TauCeti.Sphere2) originalNorthOpen originalSouthOpen

/-- Original quotient/excision square commutes on actual degree-two chains. -/
theorem actualExcision_chain_square :
    (actualNorthPair.singularChainComplexπ rationalCoefficient).f 2 ≫
      (TopPair.singularChainComplexMap actualExcision rationalCoefficient).f 2 =
    (chainMap (ContinuousMap.subtypeVal originalNorthOpen)).f 2 ≫
      (actualLocalPair.singularChainComplexπ rationalCoefficient).f 2 := by
  exact (congrArg (fun f => f.f 2)
    (TopPair.singularChainComplexπ_pair_naturality actualExcision rationalCoefficient)).symm

def actualSouthPole : originalSouthOpen :=
  ⟨cyclicSphere TauCeti.Sphere2.south, by
    rw [←sphereSouthSquare_zero 0]
    exact rotated_south_avoids_north (0,0)⟩

/-- The actual south membrane is killed by the original local quotient,
because its complete carrier lifts to the north-pole complement. -/
theorem actualSouth_quotient_zero :
    freeLoopMembrane (cyclicSphere.comp sphereSouthSquare) (-standardNorthPoleZ) ≫
      (actualLocalPair.singularChainComplexπ rationalCoefficient).f 2 = 0 := by
  have hs : freeLoopMembrane rotatedSouthCoverSquare actualSouthPole ≫
      (chainMap (ContinuousMap.subtypeVal originalSouthOpen)).f 2 =
      freeLoopMembrane (cyclicSphere.comp sphereSouthSquare) (-standardNorthPoleZ) := by
    rw [freeLoopMembrane_map]
    change freeLoopMembrane (cyclicSphere.comp sphereSouthSquare) (cyclicSphere TauCeti.Sphere2.south) = _
    rw [cyclicSphere_south]
  rw [←hs,Category.assoc]
  have hz : (chainMap (ContinuousMap.subtypeVal originalSouthOpen)).f 2 ≫
      (actualLocalPair.singularChainComplexπ rationalCoefficient).f 2 = 0 := by
    rw [←HomologicalComplex.comp_f]
    change (SSet.chainComplexMap (TopCat.toSSet.map actualLocalPair.map) rationalCoefficient ≫
      actualLocalPair.singularChainComplexπ rationalCoefficient).f 2 = 0
    rw [TopPair.chainComplexMap_comp_singularChainComplexπ]
    rfl
  rw [hz,comp_zero]

/-- Actual local image of the rotated HISTORICAL cycle is exactly the original
north membrane, since the literal south contribution vanishes in the quotient. -/
theorem actualRotatedCycle_local_chain :
    sphereMembraneCycle ≫ (chainComplexQ TauCeti.Sphere2).iCycles 2 ≫
      (chainMap cyclicSphere).f 2 ≫ (actualLocalPair.singularChainComplexπ rationalCoefficient).f 2 =
    freeLoopMembrane (cyclicSphere.comp sphereNorthSquare) standardNorthPoleZ ≫
      (actualLocalPair.singularChainComplexπ rationalCoefficient).f 2 := by
  have h := congrArg (fun a => a ≫ (actualLocalPair.singularChainComplexπ rationalCoefficient).f 2)
    rotated_historical_chain
  simpa only [Category.assoc,Preadditive.sub_comp,actualSouth_quotient_zero,sub_zero] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative740
