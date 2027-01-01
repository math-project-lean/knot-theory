import P026IncomingOrdinaryConnection
import P026IncomingCommonFrame
import P026ArrowInverseConnection

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026IncomingOrdinary
open P026Ordinary P026IncomingCollarParameter P026MixedIncomingIncidence
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open GG08Reentry1035 SourceActualIncomingRadialProjection001 Filter
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open GG28Construction P026Connection P026OrdinaryCurvature P026FullOriginalRead

variable {x d n S} {hn : 0 < n} {β : ℝ} {center : incomingCapBall}
  {q : capAttachmentOriginalPiece x d S.completion}
  {a : (retained949RegularChart x d n S q).domain}
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hR : ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction)

/-- Literal restriction of the genuine full-family arrow data, with no
choice of a new base map or chart domain. -/
def ofFull (A : P026FullBundle.Arrow x d n S hn β (.inr (.inl center)) (.inr (.inr (.inr ⟨q,a⟩)))) :
    FixedArrow x d n S hn β center q a where
  base := A.base
  smooth := A.smooth
  smooth_inverse := A.smooth_inverse
  source := A.source
  target := A.target
  projection := A.projection

namespace FixedArrow
variable (A : FixedArrow x d n S hn β center q a)

theorem originalPoint_eq (u : E4) (hu : u ∈ A.base.source) :
    P026FullOriginalRead.originalPoint x d n S hS hAb anchor
      ((incoming949Chart x d n S hn center).projection u) = A.point u := by
  apply P026FullOriginalRead.originalPoint_eq
  obtain ⟨r,hr,hπ,_⟩ := A.point_incidence u hu
  exact ⟨r,hr,hπ⟩

theorem transition_common_frame (u : E4) (hu : u ∈ A.base.source) :
    transition hS hAb anchor hR A u =
      (P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn center u).symm := by
  rw [P026IncomingCommonFrame.frame_read x d n S hS hAb anchor hR hn center u (A.capPoint u hu) rfl,
    A.originalPoint_eq hS hAb anchor u hu, LinearIsometryEquiv.symm_symm]
  exact transition_on hS hAb anchor hR A u hu

/-- The reverse is the inverse of the same fibre map at the inverse of the
same genuine base arrow. -/
def reversed (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  P026ArrowInverseConnection.reversed A.base (transition hS hAb anchor hR A) u

theorem reversed_smooth :
    ContDiffOn ℝ ∞ (fun u => (reversed hS hAb anchor hR A u).toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.target :=
  P026ArrowInverseConnection.reversed_smooth A.base (transition hS hAb anchor hR A) A.smooth_inverse
    (transition_inverse_smooth hS hAb anchor hR A)

theorem reversed_inverse_smooth :
    ContDiffOn ℝ ∞ (fun u => (reversed hS hAb anchor hR A u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.target := by
  have h := (transition_smooth hS hAb anchor hR A).comp A.smooth_inverse (fun _ hu => A.base.map_target hu)
  simpa only [reversed, P026ArrowInverseConnection.reversed, LinearIsometryEquiv.symm_symm, Function.comp_def] using h

theorem reversed_bracket (u : E4) (v w : AdjointModel) :
    reversed hS hAb anchor hR A u (nativeBracket v w) =
      nativeBracket (reversed hS hAb anchor hR A u v) (reversed hS hAb anchor hR A u w) := by
  change (transition hS hAb anchor hR A (A.base.symm u)).symm (nativeBracket v w) = _
  apply (transition hS hAb anchor hR A (A.base.symm u)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, transition_bracket]
  simp only [reversed, P026ArrowInverseConnection.reversed, LinearIsometryEquiv.apply_symm_apply]

theorem reversed_orientation (u : E4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun j => reversed hS hAb anchor hR A u (v j)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (reversed_bracket hS hAb anchor hR A u) v

theorem reversed_coefficient_change (z : E4) (hz : z ∈ A.base.target) (v : E4) (T : AdjointModel) :
    (0 : CoverCoefficients) (A.base.symm z) (fderiv ℝ A.base.symm z v)
      (reversed hS hAb anchor hR A z T) =
    reversed hS hAb anchor hR A z (actualCoefficients x d S β q a z v T) -
      fderiv ℝ (fun y => (reversed hS hAb anchor hR A y).toContinuousLinearEquiv.toContinuousLinearMap) z v T :=
  P026ArrowInverseConnection.reversed_coefficient_change A.base (transition hS hAb anchor hR A)
    0 (actualCoefficients x d S β q a) A.smooth A.smooth_inverse
    (transition_smooth hS hAb anchor hR A) (transition_inverse_smooth hS hAb anchor hR A)
    (coefficient_change hS hAb anchor hR A) z hz v T

theorem reversed_common_frame (u : E4) (hu : u ∈ A.base.target) :
    reversed hS hAb anchor hR A u =
      P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn center (A.base.symm u) := by
  change (transition hS hAb anchor hR A (A.base.symm u)).symm = _
  rw [transition_common_frame hS hAb anchor hR A _ (A.base.map_target hu), LinearIsometryEquiv.symm_symm]

end FixedArrow
end P026IncomingOrdinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
