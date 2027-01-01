import CT01ActualSelectedAllPoints
import CT01LiteralRationalOriginalPointMark
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08LiteralRationalCallsite
open CT01ActualSelectedAllPoints CT01LiteralIntegralRationalAbsolute CT01LiteralRationalOriginalPointMark
open CT01ActualAffineChart CT01ActualAffinePair CT01ActualAffineChartRelative
open CT01ActualAffineChartPositive CT01ActualGlobalSmoothOrientation CT01ActualOriginalSurfaceRay
open CT01ActualSelectedPointGivenChart CT01ActualSelectedPointMark
open Geometry.GP03.OriginalEulerRanks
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

/-- Exact original integral chain, exact original global smooth physical O,
and literal historic rational absolute/point-mark recipient. The same posted
chain is used before and after coefficient extension. -/
theorem original_CT08_actual_signed_cycle_rational_point_readback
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
    ∃ O : SmoothOrientation (n:=2) Y,
      (∀ y w, 0 < O.topForm y w ↔ actualSigmaRay x d G P y w) ∧
      ∀ (p : Y) (R : E ≃L[ℝ] E),
        0 < R.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p →
        (absoluteRestriction 2 {p}).hom
          ((integerToRationalAbsoluteH Y 2).hom (classOfActualClosedTwoChain x d G Z hZ)) =
            rationalOriginalPhysicalPointMark p R := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨O, ray, hIntegral⟩ :=
    original_signed_class_has_actual_original_all_point_smooth_marks
      x d G P t η hη hlt Z hZ U V h
  exact ⟨O, ray, rationalActualPositiveAbsolute_restriction O
    (classOfActualClosedTwoChain x d G Z hZ) hIntegral⟩

section ArchivedReceiver
variable {X : Type} [TopologicalSpace X]

/-- Old PD06 defines its absolute class via the inverse of the empty-support
projection. Any realization of that very projection reads the exact same
class as the direct coefficient map, not merely one with the same rank. -/
theorem rationalAbsolute_eq_archived_empty_support_formula
    (n : ℕ) (z : integralSingularHomology n X)
    (J : AbsoluteH X n ≅ SupportH n (univ : Set X))
    (hJ : J.hom = HomologicalComplex.homologyMap (qSubsetπ ((univ : Set X)ᶜ)) n) :
    (integerToRationalAbsoluteH X n).hom z =
      J.inv.hom ((integerToRationalRelativeH ((univ : Set X)ᶜ) n).hom
        (integralAbsoluteToRelative n ((univ : Set X)ᶜ) z)) := by
  let e := J.toLinearEquiv
  apply e.injective
  change J.hom.hom ((integerToRationalAbsoluteH X n).hom z) = e (e.symm _)
  rw [e.apply_symm_apply]
  exact (congrArg (fun f => f.hom ((integerToRationalAbsoluteH X n).hom z)) hJ).trans
    (integerToRationalAbsoluteH_restrict n univ z)

end ArchivedReceiver
#print axioms original_CT08_actual_signed_cycle_rational_point_readback
#print axioms rationalAbsolute_eq_archived_empty_support_formula
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08LiteralRationalCallsite
