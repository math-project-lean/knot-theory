import CT01ActualSelectedPointGivenChart
import CT01ActualAffineChartPositive
import CT01ActualGlobalSmoothOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSelectedPointMark
open CT01ActualAffineChart CT01ActualAffinePair CT01ActualAffineChartRelative
open CT01ActualAffineChartPositive CT01ActualGlobalSmoothOrientation CT01ActualOriginalSurfaceRay
open CT01ActualSelectedPointGivenChart
open CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct
open CT01ActualSmoothOrientationSection CT01ActualSmoothChartOverlap CT01ActualSmoothChartSign
open CT01ActualOutgoingAbsCoordinate CT01ActualAbsolutePointReadback
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingIntegerCoordinate
open CT01ActualPlaneCubeMark CT01IntegralPhysicalChartCompatibility
open CT01OriginalIntegralClockRectangle CT01OutgoingSameSeamSupportedChain
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031044Record GP031045V2 GP031050
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

/-- The given signed chain's actual integral point mark is positive for
the original globally realized physical smooth ray, at the genuine same q. -/
theorem original_signed_class_has_actual_original_same_q_smooth_mark
    (P : GP01Data x d G) (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val)
    (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z=0)
    (U : (chains Y).X 3)
    (V : (chains (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ:Set Y)).X 2)
    (h : let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ
         Z - rectangleZ (exactNativeSquarePosting x d G t η hη hlt) =
           (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    let q := sameOutgoingPoint x d G t η hη hlt
    ∃ O : SmoothOrientation (n:=2) Y,
      (∀ y w, 0 < O.topForm y w ↔ actualSigmaRay x d G P y w) ∧
      integralAbsoluteToRelative 2 ({q}:Set Y)ᶜ (classOfActualClosedTwoChain x d G Z hZ) =
        literalSmoothPointMark O q := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨O,ray,pos⟩ := actualSigmaSmoothOrientation_positive_clockAngle x d G P
  let p : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
  have orient := original_affine_chart_transition_positive x d G P t η hη hlt O (pos p)
  exact ⟨O,ray,original_signed_class_has_same_q_smooth_mark_of_positive_transition
    x d G P t η hη hlt Z hZ U V h O orient.1 orient.2⟩

#print axioms original_signed_class_has_actual_original_same_q_smooth_mark
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSelectedPointMark
