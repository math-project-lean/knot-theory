import P026GG28MixedPhysicalIncoming
import P026GG28MixedIncomingLie

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingPhysical
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG13 Geometry.GG17 Geometry.GG20 Geometry.GG25Canonical
open Geometry.GG26CanonicalFibre Window812 P012Original
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapComplement
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

abbrev Point := Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d

/-- The common actual original point on the entire punctured incoming collar. -/
def physicalPoint (p : Point x d) : Complement S.completion :=
  Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion p

/-- One actual physical frame from the fixed initial fibre, globally on the
original incoming overlap. No local chart or local axis extension is selected. -/
def physicalFrame (p : Point x d) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] Fiber S.bundle (physicalPoint x d S p) :=
  (initialFrame S hS hAb anchor).symm.trans
    (Geometry.P012IncomingFrame.frame x d S hS anchor hR hAb p)

theorem physicalFrame_apply (p : Point x d) (v : V S hS hAb anchor) :
    physicalFrame x d S hS hAb anchor hR p v =
      Geometry.P012IncomingFrame.frame x d S hS anchor hR hAb p
        ((initialFrame S hS hAb anchor).symm v) := rfl

theorem physicalFrame_original_end (p : Point x d) (v : V S hS hAb anchor) :
    actualEndAdjointFrame S.bundle false (physicalPoint x d S p)
      (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion p)
      (physicalFrame x d S hS hAb anchor hR p v) =
    Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb p
      ((initialFrame S hS hAb anchor).symm v) :=
  Geometry.P012IncomingFrame.frame_readback x d S hS anchor hR hAb p _

theorem physicalFrame_original_chart (s : Completion.Surface d.disk) (p : Point x d)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (he : physicalPoint x d S p = coverPoint n (S.atlas.charts s).chart z)
    (v : V S hS hAb anchor) :
    actualEndToOriginalModelField S.bundle (S.atlas.charts s) false z.val
      (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb p
        ((initialFrame S hS hAb anchor).symm v)) =
      (S.atlas.charts s).fiberIsometry z (he ▸ physicalFrame x d S hS hAb anchor hR p v) :=
  Geometry.P012IncomingFrame.original_chart_readback x d S hS anchor hR hAb s p z he _

theorem physicalFrame_norm (p : Point x d) (v : V S hS hAb anchor) :
    ‖physicalFrame x d S hS hAb anchor hR p v‖ = ‖v‖ :=
  (physicalFrame x d S hS hAb anchor hR p).norm_map v

theorem physicalPoint_deck [NeZero n] (k : ℤ) (p : Point x d) :
    physicalPoint x d S (Geometry.P012IncomingFrame.deck x d n k p) =
      physicalPoint x d S p :=
  Geometry.P012IncomingFrame.deck_posting x d S (NeZero.pos n) k p


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingPhysical
