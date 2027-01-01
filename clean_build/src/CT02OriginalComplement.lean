import KnotHolonomy.ContractRevision20261027.NativeActualAmbientTopologyBundle

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT02Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientExceptionalBasis NativeActualExteriorBallCover
open NativeActualExteriorLowHomology NativeActualLocalBlowupHomotopy
open NativeActualLocalOverlapTopology NativeActualFiniteUnionHomology
open NativeActualBlowdownRelativeH4 NativeActualAmbientHigherHomology

variable {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : ImmersedDisk K)

/-- The actual original exceptional inclusions, with the integral generator
of the original exceptional sphere, form this basis. -/
def exceptionalBasis : Module.Basis (ActualDoublePoint d) ℤ
    (integralSingularHomology 2 (GlobalBlowup d)) :=
  (Pi.basisFun ℤ (ActualDoublePoint d)).map (actualGlobalH2ExceptionalCoordinates d).symm

theorem exceptionalBasis_apply (y : ActualDoublePoint d) :
    exceptionalBasis d y = ExceptionalPairing.exceptionalClass d y := by
  apply (actualGlobalH2ExceptionalCoordinates d).injective
  simp only [exceptionalBasis, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, Pi.basisFun_apply,
    actualGlobalH2ExceptionalCoordinates_exceptional]

/-- The literal original finite coordinate-ball complement. -/
abbrev exterior := ↥(globalExteriorOpen d)

/-- The actual degree-three class coordinate on each physical boundary
annulus, obtained from its original radial sphere retraction. -/
def ballBoundaryCoordinates (y : ActualDoublePoint d) :
    integralSingularHomology 3 (actualPreBlowupBallOverlap d y) ≃ₗ[ℤ] ℤ :=
  (actualPreBlowupOverlapHomologyEquiv 3 d y).trans
    ((actualLocalOverlapHomologySphereEquiv 3 d y).trans
      (integralSphereTopHomologyEquiv 2 E4 (by simp)))

/-- The full boundary of the finite union of original coordinate balls,
with one actual integral sphere generator for each original double point. -/
def boundaryCoordinates :
    integralSingularHomology 3 (actualPreBlowupOverlap d) ≃ₗ[ℤ]
      (ActualDoublePoint d → ℤ) :=
  (integralSingularHomologyHomotopyEquiv 3
      (actualPreBlowupOverlapUnionHomeomorph d).symm.toHomotopyEquiv).trans
    ((actualFiniteUnionHomologyEquiv
      (fun y : ActualDoublePoint d => ↥(actualPreBlowupBallOverlap d y)) 3).trans
      (LinearEquiv.piCongrRight (fun y => ballBoundaryCoordinates d y)))

/-- Excision identifies the original shell/complement relative H4 with
the actual finite family of boundary meridians. -/
def relativeMeridianCoordinates :
    integralRelativeHomology 4 (globalExteriorOpen d : Set (PuncturedSpace d)) ≃ₗ[ℤ]
      (ActualDoublePoint d → ℤ) :=
  (actualExteriorRelativeExcisionEquiv 4 d).symm.trans
    ((actualPreBlowupConnectingH4Equiv d).trans (boundaryCoordinates d))

/-- Actual boundary meridians in the homology of the original complement.
The map is the genuine relative connecting homomorphism after actual
coordinate-ball excision, rather than a freely assigned family. -/
def meridianCombination : (ActualDoublePoint d → ℤ) →ₗ[ℤ]
    integralSingularHomology 3 (exterior d) :=
  (integralRelativeConnecting 3 (globalExteriorOpen d : Set (PuncturedSpace d))).comp
    (relativeMeridianCoordinates d).symm.toLinearMap

def boundaryMeridian (y : ActualDoublePoint d) :
    integralSingularHomology 3 (exterior d) :=
  meridianCombination d (Pi.single y 1)

/-- The remaining original shell H3 coordinate after quotienting the
coordinate-ball boundary meridians. -/
def shellH3Coordinates :
    integralSingularHomology 3 (PuncturedSpace d) ≃ₗ[ℤ] ℤ :=
  (NativeActualPunctureChartPush.actualPuncturedSpaceHomologySphereEquiv
    3 (by decide) d).trans (integralSphereTopHomologyEquiv 2 E4 (by simp))

def exteriorToShell : integralSingularHomology 3 (exterior d) →ₗ[ℤ] ℤ :=
  (shellH3Coordinates d).toLinearMap.comp
    (integralSingularHomologyMap 3
      (singularSubspaceInclusion (globalExteriorOpen d : Set (PuncturedSpace d))))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT02Original
