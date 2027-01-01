import P026GG29OrdinaryArrowRead
import P026GG28CapAssociatedFibre
import P026GG28GG30Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option linter.style.haveILetI false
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






namespace P026GG29Physical
open ASDCharacteristicNumbers
open P026FullBundle P026FullOriginalRead P026FullFamilyGroupoid Geometry.GG02.NormalizedFamily809
open GG28Construction Geometry.GG26CanonicalFibre P026GG29Ordinary P026Ordinary
open P026GG28CyclicAssociated P026GG28CapAssociated
variable {x d n S} {hn : 0 < n} {β : ℝ} [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

/-- The physical original adjoint readout uses the one constructed original
frame, composed with the actual local frame comparison. -/
def originalModelRead (i : Normalized809Index x d n S) (u : E4)
    (p : Complement S.completion) : AdjointModel ≃ₗᵢ[ℝ] Fiber S.bundle p :=
  (P026FullTransition.commonFrame hS hAb anchor hR hn i u).symm.trans
    (actualOriginalFrame S.bundle p)

/-- Every mixed and retained ordinary arrow reads the same actual original
adjoint fibre.  The hypothesis is only genuine ordinary point incidence. -/
theorem originalModelRead_arrow {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) (u : E4) (hu : u ∈ A.base.source)
    (hr : P026FullRegularity.Regular x d n S hn β i u)
    (p : Complement S.completion)
    (hp : OriginalLift x d n S ((normalized809Family x d n S hn β i).projection u) p)
    (v : AdjointModel) :
    originalModelRead hS hAb anchor hR (hn := hn) j (A.base u) p
      (P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u v) =
    originalModelRead hS hAb anchor hR (hn := hn) i u p v := by
  let Fs := P026FullTransition.commonFrame hS hAb anchor hR hn i u
  let Ft := P026FullTransition.commonFrame hS hAb anchor hR hn j (A.base u)
  have h := P026FullTransition.transition_factor g D5 hS hAb pos anchor hR D20
    A u hu hr ⟨p,hp⟩ (Fs.symm v)
  change P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u
    (Fs (Fs.symm v)) = Ft (Fs.symm v) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change actualOriginalFrame S.bundle p
    (Ft.symm (P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u v)) =
    actualOriginalFrame S.bundle p (Fs.symm v)
  rw [h, LinearIsometryEquiv.symm_apply_apply]

/- On an original retained lift this is literally the original native
`fiberIsometry` inverse, including the unchanged normalized gauge. -/
omit [NeZero n] in
theorem originalModelRead_retained (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (u : E4)
    (z : OffAxisSource n (S.atlas.charts p).chart)
    (hz : (retained950NativeGauge (retained984Weight x d n S p a.val)).symm u = z.val)
    (v : AdjointModel) :
    originalModelRead hS hAb anchor hR (hn := hn) (.inr (.inr (.inl ⟨p,a⟩))) u
      (coverPoint n (S.atlas.charts p).chart z) v = ((S.atlas.charts p).fiberIsometry z).symm v := by
  change actualOriginalFrame S.bundle (coverPoint n (S.atlas.charts p).chart z)
    ((actualRetainedFrame S.bundle (S.atlas.charts p)
      ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm u)).symm v) = _
  rw [hz]
  apply ((S.atlas.charts p).fiberIsometry z).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← actualRetainedFrame_read S.bundle (S.atlas.charts p) z]
  exact (actualRetainedFrame S.bundle (S.atlas.charts p) z.val).apply_symm_apply v

omit [NeZero n] in
theorem originalModelRead_ordinary (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (u : E4)
    (p : Complement S.completion) (v : AdjointModel) :
    originalModelRead hS hAb anchor hR (hn := hn) (.inr (.inr (.inr ⟨q,a⟩))) u p v =
      actualOriginalFrame S.bundle p v := rfl

/-- The actual full incoming transition is exactly the original GG26
associated-fibre transition, in its original initial V coordinates. -/
theorem incoming_initial_read {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b)))
    (u : E4) (v : AdjointModel) :
    initialFrame S hS hAb anchor
      (P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u v) =
    A.incoming.transition hS hAb pos anchor D20 u (initialFrame S hS hAb anchor v) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h := (GG26Data.ofActual x d S hS hAb pos anchor D20).read
    (A.incoming.index u) (initialFrame S hS hAb anchor v)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

theorem outgoing_initial_read {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) (u : E4) (v : AdjointModel) :
    initialFrame S hS hAb anchor
      (P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u v) =
    A.outgoing.transition hS hAb pos anchor D20 u (initialFrame S hS hAb anchor v) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h := (GG26Data.ofActual x d S hS hAb pos anchor D20).read
    (A.outgoing.index u) (initialFrame S hS hAb anchor v)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

/-- Literal regular-cap readback in the actual associated quotient; it is
independent of the incoming ordinary branch selected by GG06. -/
theorem incoming_associated_read {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b)))
    (u : E4) (hu : u ∈ A.base.source) (v : AdjointModel) :
    represented (incomingAction n hn) (originalRho hS hAb pos anchor D20)
      (incoming863InverseChart b (A.base u))
      (initialFrame S hS hAb anchor
        (P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u v)) =
    represented (incomingAction n hn) (originalRho hS hAb pos anchor D20)
      (incoming863InverseChart a u) (initialFrame S hS hAb anchor v) := by
  rw [incoming_initial_read g D5 hS hAb pos anchor hR D20 A u v]
  exact incoming_arrow_readback hS hAb pos anchor D20 A.incoming u hu _

/-- Literal regular-cap readback in the same original outgoing associated
quotient, with the original positive deck and the same chosen initial V. -/
theorem outgoing_associated_read {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b))
    (u : E4) (hu : u ∈ A.base.source) (v : AdjointModel) :
    represented (outgoingAction x d n hn) (originalRho hS hAb pos anchor D20)
      (P026GG28CapGlobalOutgoing.physicalLift x d n S hn b (A.base u))
      (initialFrame S hS hAb anchor
        (P026FullTransition.transition g D5 hS hAb pos anchor hR D20 A u v)) =
    represented (outgoingAction x d n hn) (originalRho hS hAb pos anchor D20)
      (P026GG28CapGlobalOutgoing.physicalLift x d n S hn a u)
      (initialFrame S hS hAb anchor v) := by
  rw [outgoing_initial_read g D5 hS hAb pos anchor hR D20 A u v]
  exact outgoing_arrow_readback hS hAb pos anchor D20 A.outgoing u hu _

#print axioms originalModelRead_arrow
#print axioms originalModelRead_retained
#print axioms incoming_associated_read
#print axioms outgoing_associated_read
end P026GG29Physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
