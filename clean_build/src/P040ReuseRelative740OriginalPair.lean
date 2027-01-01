import P040ReuseRelative740Primitive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative740
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261109
open SourceSphereMembraneCycle001 SourceFreeLoopMembrane
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open Rotation734 Equator736
abbrev originalNorthOpen : Set TauCeti.Sphere2 := {-standardNorthPoleZ}ᶜ
abbrev originalSouthOpen : Set TauCeti.Sphere2 := {standardNorthPoleZ}ᶜ
/-- Ordered pair: first the south-pole complement, then the north-pole complement. -/
abbrev actualNorthPair : TopPair :=
  TopPair.interPair (X:=TopCat.of TauCeti.Sphere2) originalNorthOpen originalSouthOpen

def actualNorthPole : originalNorthOpen :=
  ⟨cyclicSphere TauCeti.Sphere2.north, by
    rw [←sphereNorthSquare_zero 0]
    exact rotated_north_avoids_south (0,0)⟩

def actualRelativeBase : actualNorthPair.snd :=
  ⟨⟨cyclicSphere sphereEquatorBase, by
    rw [←sphereEquatorLoop.source,←sphereNorthSquare_one]
    exact rotated_north_avoids_south (1,0)⟩, by
    change cyclicSphere sphereEquatorBase ≠ standardNorthPoleZ
    rw [←sphereEquatorLoop.source,←sphereSouthSquare_one]
    exact rotated_south_avoids_north (1,0)⟩

def actualRelativeLoop : Path actualRelativeBase actualRelativeBase where
  toFun t := ⟨⟨cyclicSphere (sphereEquatorLoop t), by
    rw [←sphereNorthSquare_one]
    exact rotated_north_avoids_south (1,t)⟩, by
      change cyclicSphere (sphereEquatorLoop t) ≠ standardNorthPoleZ
      rw [←sphereSouthSquare_one]
      exact rotated_south_avoids_north (1,t)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact cyclicSphere.continuous.comp sphereEquatorLoop.continuous
  source' := by apply Subtype.ext; apply Subtype.ext; exact congrArg cyclicSphere sphereEquatorLoop.source
  target' := by apply Subtype.ext; apply Subtype.ext; exact congrArg cyclicSphere sphereEquatorLoop.target

def actualNorthMembrane : rationalCoefficient ⟶ (chainComplexQ actualNorthPair.fst).X 2 :=
  freeLoopMembrane rotatedNorthCoverSquare actualNorthPole

theorem actualNorthMembrane_relative_boundary :
    actualNorthMembrane ≫ (chainComplexQ actualNorthPair.fst).d 2 1 =
      loopCycle actualRelativeLoop ≫ (chainComplexQ actualNorthPair.snd).iCycles 1 ≫
        (pairSubspaceChainMap actualNorthPair).f 1 := by
  have hz (t : unitInterval) : rotatedNorthCoverSquare (0,t) = actualNorthPole := by
    apply Subtype.ext
    exact congrArg cyclicSphere (sphereNorthSquare_zero t)
  have ho (t : unitInterval) : rotatedNorthCoverSquare (1,t) =
      (actualRelativeLoop.map actualNorthPair.map.hom.continuous) t := by
    apply Subtype.ext
    change cyclicSphere (sphereNorthSquare (1,t)) = cyclicSphere (sphereEquatorLoop t)
    exact congrArg cyclicSphere (sphereNorthSquare_one t)
  have hs (t : unitInterval) : rotatedNorthCoverSquare (t,0) = rotatedNorthCoverSquare (t,1) := by
    apply Subtype.ext
    exact congrArg cyclicSphere (sphereNorthSquare_side t)
  rw [actualNorthMembrane,freeLoopMembrane_boundary _ _
    (actualRelativeLoop.map actualNorthPair.map.hom.continuous) hz ho hs,
    ←pathChain_map,←Category.assoc,loopCycle_iCycles]
  rfl

def actualNorthRelativeClass : rationalCoefficient ⟶ actualNorthPair.singularHomology rationalCoefficient 2 :=
  relativeMembraneClass actualNorthPair actualNorthMembrane (loopCycle actualRelativeLoop)
    actualNorthMembrane_relative_boundary

/-- ORIGINAL relative connecting map, evaluated on the literal rotated north
membrane: positive loop class, with no basis or orientation assumption. -/
theorem actualNorthRelativeClass_boundary :
    actualNorthRelativeClass ≫ actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl =
      loopClassMap actualRelativeLoop :=
  relativeMembraneClass_boundary actualNorthPair actualNorthMembrane
    (loopCycle actualRelativeLoop) actualNorthMembrane_relative_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative740
