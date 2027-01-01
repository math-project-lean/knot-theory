import P012IncomingFrame
import P012OutgoingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre Geometry.GG21PositiveAxisPoint
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingNativeDeck001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingAttachment001 SourceActualIncomingRadialProjection001
open SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001
open SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

include hS hAb hPositive anchor hR in
/-- The original positive convention uses one actual cap gauge for every
original chart. Its invertibility identifies the integer fibre actions;
there is no new action or caller-supplied comparison. -/
theorem incoming_original_chart_actions_agree
    (s t : Completion.Surface d.disk) (k : ℤ)
    (q : incomingComplementOpen) (A : AdjointModel) :
    (S.atlas.charts s).isotropy k A=(S.atlas.charts t).isotropy k A := by
  apply (actualModelGaugeIsometry
    (actualIncomingNativeCapGauge S hS anchor hR hAb
      (actualIncomingNativeCapRotation (deckCircle n k) q))).injective
  exact (actualIncomingNativeCapGauge_original_isotropy S hS anchor hAb hR
    hPositive s k q A).trans
    (actualIncomingNativeCapGauge_original_isotropy S hS anchor hAb hR
      hPositive t k q A).symm

include hR in
/-- Incoming native integer slots read the same actual GG26 finite positive
action on the original common physical initial fibre. -/
theorem incoming_reads_actual_GG26_action
    (s : Completion.Surface d.disk) (k : ℤ) (q : incomingComplementOpen)
    (v : V S hS hAb anchor) :
    (initialFrame S hS hAb anchor).symm
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action
        (k : ZMod n)) v) =
      (S.atlas.charts s).isotropy k ((initialFrame S hS hAb anchor).symm v) := by
  rw [(GG26Data.ofActual x d S hS hAb hPositive anchor D20).read,
    GG26.originalFiniteIsometry_intCast]
  exact incoming_original_chart_actions_agree x d S hS hAb hPositive anchor hR
    (positiveAxisSurface (d:=d.disk) anchor) s k q _

theorem incoming_product_actual_GG26_signed_deck
    (s : Completion.Surface d.disk) (k : ℤ)
    (p : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)
    (v : V S hS hAb anchor) :
    Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb
      (Geometry.P012IncomingFrame.deck x d n k p)
      ((initialFrame S hS hAb anchor).symm
        (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action
          (k : ZMod n)) v)) =
    Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb p
      ((initialFrame S hS hAb anchor).symm v) := by
  rw [incoming_reads_actual_GG26_action x d S hS hAb hPositive anchor D20 hR s k
    (incomingAttachmentComplementPoint x d p) v]
  exact Geometry.P012IncomingFrame.frameOperator_signed_deck x d S hS anchor hR hAb
    hPositive s k p _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.incoming_reads_actual_GG26_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.incoming_product_actual_GG26_signed_deck
