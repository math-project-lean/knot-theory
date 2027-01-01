import CT01ActualOutgoingIntegerCoordinate
noncomputable section
set_option autoImplicit false
set_option warningAsError false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualPointChainCompare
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

open CT01ActualOutgoingIntegerCoordinate CT01ActualLocalSquareNative
open CT01OriginalIntegralClockRectangle CT01OutgoingSameSeamSupportedChain
open CategoryTheory.Limits

theorem same_point_relative_projection_diff_boundary
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val)
    (Z : (chains Y).X 2) (U : (chains Y).X 3)
    (V : (chains (({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ : Set Y)).X 2)
    (h : let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
         Z - rectangleZ (exactNativeSquarePosting x d G t η hη hlt) =
           (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V) :
    let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
    let P := (integralRelativeChainSequence A).g
    (P.f 2).hom Z - (P.f 2).hom
        (rectangleZ (exactNativeSquarePosting x d G t η hη hlt)) =
      (integralRelativeChains A).d 3 2 ((P.f 3).hom U) := by
  let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
  let R := integralRelativeChains A
  let P : chains Y ⟶ R := (integralRelativeChainSequence A).g
  let C := rectangleZ (exactNativeSquarePosting x d G t η hη hlt)
  change Z - C = (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V at h
  change (P.f 2).hom Z - (P.f 2).hom C = (R.d 3 2).hom ((P.f 3).hom U)
  have hZero : (P.f 2).hom ((push (subtypeInclusion A)).f 2 V) = 0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => HomologicalComplex.Hom.f k 2)
        (integralRelativeChainSequence A).zero) V
  have hComm : (R.d 3 2).hom ((P.f 3).hom U) =
      (P.f 2).hom ((chains Y).d 3 2 U) :=
    ConcreteCategory.congr_hom (P.comm 3 2) U
  have hMap := congrArg (P.f 2).hom h
  rw [map_sub, map_add, hZero, add_zero] at hMap
  exact hMap.trans hComm.symm

#print axioms same_point_relative_projection_diff_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualPointChainCompare
