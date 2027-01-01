import P026MixedIncomingPhysicalFrame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000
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
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem physicalPoint_mem (p : Point x d) :
    (physicalPoint x d S p).val ∈ actualEndOpen S.completion false :=
  Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion p

theorem actualEnd_transport {q r : Complement S.completion}
    (hq : q.val ∈ actualEndOpen S.completion false)
    (hr : r.val ∈ actualEndOpen S.completion false)
    (e : q = r) (v : Fiber S.bundle q) :
    actualEndAdjointFrame S.bundle false r hr (e ▸ v) =
      actualEndAdjointFrame S.bundle false q hq v := by
  subst r
  rfl

theorem physicalFrame_actual_signed_deck [NeZero n]
    (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
    (s : Completion.Surface d.disk) (k : ℤ) (p : Point x d) (v : V S hS hAb anchor) :
    physicalPoint_deck x d S k p ▸
      physicalFrame x d S hS hAb anchor hR (Geometry.P012IncomingFrame.deck x d n k p)
        (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action
          (k : ZMod n)) v) = physicalFrame x d S hS hAb anchor hR p v := by
  apply (SourceActualTwoCapEndFrame.actualEndAdjointFrame S.bundle false
    (physicalPoint x d S p)
    (physicalPoint_mem x d S p)).injective
  rw [actualEnd_transport (x := x) (d := d) S
    (q := physicalPoint x d S (Geometry.P012IncomingFrame.deck x d n k p))
    (r := physicalPoint x d S p)
    (physicalPoint_mem x d S (Geometry.P012IncomingFrame.deck x d n k p))
    (physicalPoint_mem x d S p) (physicalPoint_deck x d S k p)]
  rw [physicalFrame_original_end, physicalFrame_original_end]
  exact incoming_product_actual_GG26_signed_deck x d S hS hAb hPositive anchor D20 hR s k p v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingPhysical
