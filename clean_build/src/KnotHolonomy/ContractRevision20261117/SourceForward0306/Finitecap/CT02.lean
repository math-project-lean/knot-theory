import CT02OriginalMeridianBasis
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientExceptionalBasis NativeActualExteriorBallCover
open NativeActualExteriorLowHomology NativeActualLocalBlowupHomotopy
open NativeActualLocalOverlapTopology NativeActualAmbientHigherHomology
open NativeActualCompactAmbientH0 NativeActualAmbientH1 NativeActualAmbientHomologyConsequences

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- Original CT02, over the original compact blowup and its actual coordinate
ball cover. The supplied CT01 packet keeps the same retained/cap geometry
and the original embedding; every homology group below has integral
coefficients. The constructor uses the frozen V001 proofs directly. -/
structure CT02Data where
  ct01 : CT01Data x d S.completion
  ct01_exact : ct01 = actual_CT01Data x d S.completion
  exterior_cover :
    (globalExteriorOpen d.disk : Set (PuncturedSpace d.disk)) ∪
      actualPreBlowupBallUnion d.disk = Set.univ
  exterior_h1_zero : Subsingleton (integralSingularHomology 1 (CT02Original.exterior d.disk))
  exterior_h2_zero : Subsingleton (integralSingularHomology 2 (CT02Original.exterior d.disk))
  exteriorH3 : CT02Original.ComplementH3Data d.disk
  exteriorExcision : integralRelativeHomology 4 (actualPreBlowupOverlap d.disk) ≃ₗ[ℤ]
    integralRelativeHomology 4 (globalExteriorOpen d.disk : Set (PuncturedSpace d.disk))
  exteriorExcision_exact : exteriorExcision = actualExteriorRelativeExcisionEquiv 4 d.disk
  localRetraction : ∀ y : ActualDoublePoint d.disk,
    ContinuousMap.HomotopyEquiv (globalLocalOpen d.disk y) BlowupSphere
  localRetraction_forward : ∀ y,
    (localRetraction y).toFun = actualLocalSphereMap d.disk y
  localRetraction_inverse : ∀ y,
    (localRetraction y).invFun = actualLocalExceptionalMap d.disk y
  local_exceptional_push : ∀ y : ActualDoublePoint d.disk,
    integralSingularHomologyMap 2 (actualLocalInclusionMap d.disk y)
      (actualLocalExceptionalClass d.disk y) = exceptionalClass d.disk y
  exceptionalCoordinates : integralSingularHomology 2 (GlobalBlowup d.disk) ≃ₗ[ℤ]
    (ActualDoublePoint d.disk → ℤ)
  exceptionalCoordinates_exact : exceptionalCoordinates = actualGlobalH2ExceptionalCoordinates d.disk
  exceptionalCoordinates_exceptional : ∀ y,
    exceptionalCoordinates (exceptionalClass d.disk y) = Pi.single y 1
  exceptionalCoordinates_combination : ∀ a,
    exceptionalCoordinates (exceptionalCombination d.disk a) = a
  exceptionalCombination_bijective : Function.Bijective (exceptionalCombination d.disk)
  exceptionalBasis : Module.Basis (ActualDoublePoint d.disk) ℤ
    (integralSingularHomology 2 (GlobalBlowup d.disk))
  exceptionalBasis_apply : ∀ y,
    exceptionalBasis y = exceptionalClass d.disk y
  h0Coordinates : integralSingularHomology 0 (GlobalBlowup d.disk) ≃ₗ[ℤ] ℤ
  h1_zero : Subsingleton (integralSingularHomology 1 (GlobalBlowup d.disk))
  h3Coordinates : integralSingularHomology 3 (GlobalBlowup d.disk) ≃ₗ[ℤ] ℤ
  h4_zero : Subsingleton (integralSingularHomology 4 (GlobalBlowup d.disk))
  higher_zero : ∀ k : ℕ, 4 ≤ k → Subsingleton (integralSingularHomology k (GlobalBlowup d.disk))
  original_remaining : RemainingHomologySizes d.disk

/-- Construct all original CT02 integral outputs from the fixed original
geometry, retaining the native actual exceptional sphere maps and actual
Mayer-Vietoris/excision proofs. No target homology fact is a new hypothesis. -/
def actual_CT02Data_fromRaw : CT02Data x d n S where
  ct01 := actual_CT01Data x d S.completion
  ct01_exact := rfl
  exterior_cover := actualExteriorBallCover d.disk
  exterior_h1_zero := actualExteriorH1_subsingleton d.disk
  exterior_h2_zero := actualExteriorH2_subsingleton d.disk
  exteriorH3 := CT02Original.actualComplementH3Data d.disk
  exteriorExcision := actualExteriorRelativeExcisionEquiv 4 d.disk
  exteriorExcision_exact := rfl
  localRetraction := actualGlobalLocalHomotopySphere d.disk
  localRetraction_forward := fun _ => rfl
  localRetraction_inverse := fun _ => rfl
  local_exceptional_push := actualLocalExceptionalClass_global_image d.disk
  exceptionalCoordinates := actualGlobalH2ExceptionalCoordinates d.disk
  exceptionalCoordinates_exact := rfl
  exceptionalCoordinates_exceptional := actualGlobalH2ExceptionalCoordinates_exceptional d.disk
  exceptionalCoordinates_combination := actualGlobalH2ExceptionalCoordinates_combination d.disk
  exceptionalCombination_bijective := actualExceptionalCombination_bijective d.disk
  exceptionalBasis := CT02Original.exceptionalBasis d.disk
  exceptionalBasis_apply := CT02Original.exceptionalBasis_apply d.disk
  h0Coordinates := actualGlobalBlowup_homologyZeroEquiv d.disk
  h1_zero := actualGlobalBlowupH1_subsingleton d.disk
  h3Coordinates := actualGlobalBlowupH3Coordinates d.disk
  h4_zero := actualGlobalBlowupH4_subsingleton d.disk
  higher_zero := fun k hk => actualGlobalBlowupHigherHomology_subsingleton k hk d.disk
  original_remaining := actualOriginalRemainingHomologySizes d.disk

#print axioms actual_CT02Data_fromRaw

end KnotHolonomy.ContractRevision20261117.SourceForward0306
