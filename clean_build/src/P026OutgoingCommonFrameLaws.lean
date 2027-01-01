import P026OutgoingCommonFrame
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingCommonFrame
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open P026Ordinary GG06.Reentry981 GG02.Reentry1012 Filter


open P026FullOriginalRead P026MixedOutgoingRegular Geometry.GG26CanonicalFibre
open P026GG28CapGlobalOutgoing P026Ordinary

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)


variable [NeZero n]

/-- Literal positive deck iteration on the actual regular seam. -/
def seamIterate (b : regularInterior x d n) (j : ℕ) : regularInterior x d n :=
  ⟨(actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val, by
    rw [show ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val).val.1 =
      b.val.val.1 from seam_deck_parameter x d n b.val j]
    exact b.property⟩

theorem seamIterate_cap (b : regularInterior x d n) (j : ℕ) :
    (seamIterate x d n b j).val.val.2 =
      (capFilledPositiveDeck x d n)^[j] b.val.val.2 :=
  seam_deck_cap x d n b.val j

theorem seamIterate_point (b : regularInterior x d n) (j : ℕ) :
    (actualGG24FromRegularSeam x d n S.completion (seamIterate x d n b j)).val.2.val =
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val := by
  apply Subtype.ext
  change originalCollarAmbient x d S.completion true
    (((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val).val.1) =
      originalCollarAmbient x d S.completion true b.val.val.1
  rw [seam_deck_parameter]

omit [NeZero n] in
theorem originalFrame_inverse_heq {p q : Complement S.completion} (h : p = q)
    {v : Fiber S.bundle p} {w : Fiber S.bundle q} (hv : HEq v w) :
    (actualOriginalFrame S.bundle p).symm v = (actualOriginalFrame S.bundle q).symm w := by
  subst q
  exact congrArg (actualOriginalFrame S.bundle p).symm (eq_of_heq hv)

variable (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
include hPositive D20

/-- The common outgoing physical model intertwines the exact original
signed GG26 action at every actual positive seam clock. -/
theorem isometry_model_action (b : regularInterior x d n) (j : ℕ) (v : AdjointModel) :
    P026OutgoingGlobal.isometry x d S hS hAb anchor
      (actualGG24FromRegularSeam x d n S.completion (seamIterate x d n b j))
      (GG26.originalFiniteIsometry S.bundle
        (S.atlas.charts (GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor))
        (j : ZMod n) v) =
    P026OutgoingGlobal.isometry x d S hS hAb anchor
      (actualGG24FromRegularSeam x d n S.completion b) v := by
  have h := (regularFrame_original x d n S hS hAb hPositive anchor D20
    (seamIterate x d n b j) (rho S hS hAb anchor (j : ZMod n)
      (initialFrame S hS hAb anchor v))).symm.trans
    ((full_frame_every_clock x d n S hS hAb hPositive anchor D20 b j
      (initialFrame S hS hAb anchor v)).trans
      (regularFrame_original x d n S hS hAb hPositive anchor D20 b
        (initialFrame S hS hAb anchor v)))
  have hrho : rho S hS hAb anchor (j : ZMod n) (initialFrame S hS hAb anchor v) =
      initialFrame S hS hAb anchor
        (GG26.originalFiniteIsometry S.bundle
          (S.atlas.charts (GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor))
          (j : ZMod n) v) := by
    simp only [rho, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hrho] at h
  exact originalFrame_inverse_heq x d n S (seamIterate_point x d n S b j) h

/-- On the original image, the actual outgoing cap-cap transition sends
one common frame to the other. The original-image premise is exactly what
mixed triples obtain from any noncap vertex. -/
theorem outgoing_transition_frame {hn : 0 < n} {q r : actual962FullPiece x d n}
    (A : P026GG28CapGlobalOutgoing.FixedArrow x d n S hn q r)
    (u : E4) (hu : u ∈ A.base.source)
    (hl : ∃ p, OriginalLift x d n S
      ((outgoing809NormalizedChart x d n S hn q).projection u) p)
    (T : AdjointModel) :
    GG26.originalFiniteIsometry S.bundle
      (S.atlas.charts (GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor))
      (A.index u) (frame x d n S hS hAb anchor hn q u T) =
      frame x d n S hS hAb anchor hn r (A.base u) T := by
  obtain ⟨p,hp⟩ := hl
  obtain ⟨b,hb,_hpoint⟩ := original_lift_regular_seam x d n S hn q u (A.source hu) p hp
  let b' := seamIterate x d n b (A.exponent u)
  have hb' : b'.val.val.2 = physicalLift x d n S hn r (A.base u) := by
    change (seamIterate x d n b (A.exponent u)).val.val.2 = _
    rw [seamIterate_cap, hb]
    exact (A.exponent_physical_readback u hu).symm
  rw [frame_read x d n S hS hAb anchor hn q u b hb,
    frame_read x d n S hS hAb anchor hn r (A.base u) b' hb']
  apply (P026OutgoingGlobal.isometry x d S hS hAb anchor
    (actualGG24FromRegularSeam x d n S.completion b')).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := isometry_model_action x d n S hS hAb anchor hPositive D20 b (A.exponent u)
    ((P026OutgoingGlobal.isometry x d S hS hAb anchor
      (actualGG24FromRegularSeam x d n S.completion b)).symm T)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

#print axioms isometry_model_action
#print axioms outgoing_transition_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingCommonFrame
