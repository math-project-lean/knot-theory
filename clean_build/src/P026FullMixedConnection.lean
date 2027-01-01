import P026FullModelPieces
import P026FullOutgoingPieces
import P026ConstantFrameCalculus
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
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


namespace P026FullModelPieces
open Filter ASDCharacteristicNumbers
open GG28Construction P026Connection Geometry.GG26CanonicalFibre P026FullBundle
variable {x d n S} {hn : 0 < n} {β : ℝ}

section Incoming
variable [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D20 : GG20Data x d S anchor)
  {p : Completion.Surface d.disk} {a : retained949Domain x d n S p} {b : incomingCapBall}

theorem retainedIncoming_derivative
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b)))
    (u : E4) (hu : u ∈ A.base.source) (w : E4) (v : AdjointModel) :
    fderiv ℝ (fun y => (retainedIncoming g D5 hS hAb pos anchor hR D20 A y).toContinuousLinearEquiv.toContinuousLinearMap) u w v =
      retainedIncoming g D5 hS hAb pos anchor hR D20 A u (retained809Coefficients x d S hS p a u w v) := by
  have hd := ((P026MixedIncomingGlue.transition_smooth g D5 hS hAb pos anchor hR D20 A.retainedIncoming).contDiffAt
    (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  unfold retainedIncoming
  rw [postcompose_isometry_derivative _ _ u hd]
  rw [P026MixedIncomingConnection.transition_derivative g D5 hS hAb pos anchor hR D20 A.retainedIncoming u hu w v]
  rfl

theorem retainedIncoming_coefficient_change
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b)))
    (u : E4) (hu : u ∈ A.base.source) (w : E4) (v : AdjointModel) :
    (0 : LocalCoefficients AdjointModel) (A.base u) (fderiv ℝ A.base u w) (retainedIncoming g D5 hS hAb pos anchor hR D20 A u v) =
      retainedIncoming g D5 hS hAb pos anchor hR D20 A u (retained809Coefficients x d S hS p a u w v) -
      fderiv ℝ (fun y => (retainedIncoming g D5 hS hAb pos anchor hR D20 A y).toContinuousLinearEquiv.toContinuousLinearMap) u w v := by
  rw [retainedIncoming_derivative g D5 hS hAb pos anchor hR D20 A u hu w v, sub_self]
  rfl

theorem incomingRetained_bracket
    (A : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inr (.inl ⟨p,a⟩))))
    (u : E4) (hu : u ∈ A.base.source) (v w : AdjointModel) :
    incomingRetained g D5 hS hAb pos anchor hR D20 A u (nativeBracket v w) =
      nativeBracket (incomingRetained g D5 hS hAb pos anchor hR D20 A u v) (incomingRetained g D5 hS hAb pos anchor hR D20 A u w) := by
  unfold incomingRetained
  apply (retainedIncoming g D5 hS hAb pos anchor hR D20 A.inverse (A.base u)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    retainedIncoming_bracket g D5 hS hAb pos anchor hR D20 A.inverse (A.base u) (A.base.map_source hu)]
  simp only [LinearIsometryEquiv.apply_symm_apply]

theorem incomingRetained_coefficient_change
    (A : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inr (.inl ⟨p,a⟩))))
    (u : E4) (hu : u ∈ A.base.source) (w : E4) (v : AdjointModel) :
    retained809Coefficients x d S hS p a (A.base u) (fderiv ℝ A.base u w) (incomingRetained g D5 hS hAb pos anchor hR D20 A u v) =
      incomingRetained g D5 hS hAb pos anchor hR D20 A u ((0 : LocalCoefficients AdjointModel) u w v) -
      fderiv ℝ (fun y => (incomingRetained g D5 hS hAb pos anchor hR D20 A y).toContinuousLinearEquiv.toContinuousLinearMap) u w v := by
  exact P026ArrowInverseConnection.reversed_coefficient_change A.inverse.base
    (retainedIncoming g D5 hS hAb pos anchor hR D20 A.inverse) (retained809Coefficients x d S hS p a) 0
    A.smooth_inverse A.smooth
    (retainedIncoming_smooth g D5 hS hAb pos anchor hR D20 A.inverse) (retainedIncoming_inverse_smooth g D5 hS hAb pos anchor hR D20 A.inverse)
    (retainedIncoming_coefficient_change g D5 hS hAb pos anchor hR D20 A.inverse) u hu w v
end Incoming

section Outgoing
variable [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  {p : Completion.Surface d.disk} {a : retained949Domain x d n S p} {b : actual962FullPiece x d n}

theorem retainedOutgoing_derivative
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inl b))
    (u : E4) (hu : u ∈ A.base.source) (w : E4) (v : AdjointModel) :
    fderiv ℝ (fun y => (retainedOutgoing g D5 hS hAb pos anchor D20 A y).toContinuousLinearEquiv.toContinuousLinearMap) u w v =
      retainedOutgoing g D5 hS hAb pos anchor D20 A u (retained809Coefficients x d S hS p a u w v) := by
  have hd := ((P026MixedOutgoingGlue.transition_smooth g D5 hS hAb pos anchor D20 A.retainedOutgoing).contDiffAt
    (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  unfold retainedOutgoing
  rw [postcompose_isometry_derivative _ _ u hd]
  rw [P026MixedOutgoingConnection.transition_derivative g D5 hS hAb pos anchor D20 A.retainedOutgoing u hu w v]
  rfl

theorem retainedOutgoing_coefficient_change
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inl b))
    (u : E4) (hu : u ∈ A.base.source) (w : E4) (v : AdjointModel) :
    (0 : LocalCoefficients AdjointModel) (A.base u) (fderiv ℝ A.base u w) (retainedOutgoing g D5 hS hAb pos anchor D20 A u v) =
      retainedOutgoing g D5 hS hAb pos anchor D20 A u (retained809Coefficients x d S hS p a u w v) -
      fderiv ℝ (fun y => (retainedOutgoing g D5 hS hAb pos anchor D20 A y).toContinuousLinearEquiv.toContinuousLinearMap) u w v := by
  rw [retainedOutgoing_derivative g D5 hS hAb pos anchor D20 A u hu w v, sub_self]
  rfl

theorem outgoingRetained_bracket
    (A : Arrow x d n S hn β (.inl b) (.inr (.inr (.inl ⟨p,a⟩))))
    (u : E4) (hu : u ∈ A.base.source) (v w : AdjointModel) :
    outgoingRetained g D5 hS hAb pos anchor D20 A u (nativeBracket v w) =
      nativeBracket (outgoingRetained g D5 hS hAb pos anchor D20 A u v) (outgoingRetained g D5 hS hAb pos anchor D20 A u w) := by
  unfold outgoingRetained
  apply (retainedOutgoing g D5 hS hAb pos anchor D20 A.inverse (A.base u)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    retainedOutgoing_bracket g D5 hS hAb pos anchor D20 A.inverse (A.base u) (A.base.map_source hu)]
  simp only [LinearIsometryEquiv.apply_symm_apply]

theorem outgoingRetained_coefficient_change
    (A : Arrow x d n S hn β (.inl b) (.inr (.inr (.inl ⟨p,a⟩))))
    (u : E4) (hu : u ∈ A.base.source) (w : E4) (v : AdjointModel) :
    retained809Coefficients x d S hS p a (A.base u) (fderiv ℝ A.base u w) (outgoingRetained g D5 hS hAb pos anchor D20 A u v) =
      outgoingRetained g D5 hS hAb pos anchor D20 A u ((0 : LocalCoefficients AdjointModel) u w v) -
      fderiv ℝ (fun y => (outgoingRetained g D5 hS hAb pos anchor D20 A y).toContinuousLinearEquiv.toContinuousLinearMap) u w v := by
  exact P026ArrowInverseConnection.reversed_coefficient_change A.inverse.base
    (retainedOutgoing g D5 hS hAb pos anchor D20 A.inverse) (retained809Coefficients x d S hS p a) 0
    A.smooth_inverse A.smooth
    (retainedOutgoing_smooth g D5 hS hAb pos anchor D20 A.inverse) (retainedOutgoing_inverse_smooth g D5 hS hAb pos anchor D20 A.inverse)
    (retainedOutgoing_coefficient_change g D5 hS hAb pos anchor D20 A.inverse) u hu w v
end Outgoing

end P026FullModelPieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
