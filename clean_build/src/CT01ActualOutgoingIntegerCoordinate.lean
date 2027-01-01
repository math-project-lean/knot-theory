import CT01ActualOutgoingPointMap
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingIntegerCoordinate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CT01ActualRetainedClockAngleSquare CT01CurrentOutgoingPhysicalProductCollar
open CategoryTheory
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

open CT01ActualOutgoingOpenSquare CT01OriginalOutgoingPointedProduct
open DifferentialGeometry.Topology
open CategoryTheory
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "J" => (Ioo (0:ℝ) 1)

open CT01ActualOutgoingPointExcision CT01NativeSquareRadial
local notation "Q" => unitInterval × unitInterval

open CT01ActualOutgoingSquarePair
local notation "p0" => CT01NativeSquareRadial.center

open CT01ActualOutgoingPointIso
open CT01ActualOutgoingPointMap
open CT01NativeSquarePerimeter CT01NativeSquareBoundaryLift CT01NativeSquarePositiveWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

theorem exactPostingMapsPuncture (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    MapsTo (exactNativeSquarePosting x d G t η hη hlt) puncture
      (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ) :=
  Classical.choose (original_same_outgoing_point_map_bijective x d G t η hη hlt)

def exactPostingPointEquiv (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    integralRelativeHomology 2 puncture ≃ₗ[ℤ]
      integralRelativeHomology 2 (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ) :=
  LinearEquiv.ofBijective
    (integralRelativeHomologyMap 2 (exactNativeSquarePosting x d G t η hη hlt)
      (exactPostingMapsPuncture x d G t η hη hlt))
    (Classical.choose_spec (original_same_outgoing_point_map_bijective x d G t η hη hlt))

/-- The integer coordinate is detected by genuine angle winding, after the
inverse of the ACTUAL closed square posting on same-point local H₂. -/
def originalOutgoingIntegralPointCoordinate
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    integralRelativeHomology 2 (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ) →ₗ[ℤ] ℤ :=
  circleH1CoordinatesZ.toLinearMap.comp
    ((integralSingularHomologyMap 1 normalizedPuncturedSquareClock).comp
      ((integralRelativeConnecting 1 puncture).comp
        (exactPostingPointEquiv x d G t η hη hlt).symm.toLinearMap))

theorem original_actual_posted_square_coordinate_one
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    originalOutgoingIntegralPointCoordinate x d G t η hη hlt
      (integralRelativeHomologyMap 2 (exactNativeSquarePosting x d G t η hη hlt)
        (exactPostingMapsPuncture x d G t η hη hlt) (squareRelative2ClassZ p0 center_interior)) = 1 := by
  let E := exactPostingPointEquiv x d G t η hη hlt
  let mu : integralRelativeHomology 2 puncture := squareRelative2ClassZ p0 center_interior
  let test : integralRelativeHomology 2 puncture → ℤ := fun z =>
    circleH1CoordinatesZ (integralSingularHomologyMap 1 normalizedPuncturedSquareClock
      (integralRelativeConnecting 1 puncture z))
  show test (E.symm (E mu)) = 1
  exact (congrArg test (E.symm_apply_apply mu)).trans native_square_connecting_degree_one

#print squareRelative2ClassZ
#print squareRelative2CycleZ
#print squareRelative2ChainZ
#check moduleHomologyClass_map
#check moduleHomologyClass_eq_iff
#print squareRelative2ClassMapZ
#check squareRelative2CycleZ_iCycles
#check nativeRelativeProjectionZ
#print axioms original_actual_posted_square_coordinate_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingIntegerCoordinate
