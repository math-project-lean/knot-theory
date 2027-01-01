import SevenErrors
import TwoEndTests
import OutgoingMassRead
import AddedStar
import RightIntegral
import RetainedMassProduct
import RetainedLift
import RawProjection
import PhysicalControls
import CutBySlots
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import CapTangentSquare

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 10000

open Set Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
  SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P037SameWitness
open Knot036.Atlas

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor


theorem incoming_pair (ti : (Cap false).TargetCore) (tO : (Cap true).TargetCore)
    (a : incomingCapBall) (z : E4) (hz : z ∈ (ch (.inr (.inl a))).domain) (v : Fin 2 → E4) :
    Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR
        (runLinear G₀ (ti, tO)) (.inr (.inl a)) z v =
      g ((ch (.inr (.inl a))).projection z) •
        ((frame).symm (ti.1.val () z Fin.elim0), (frame).symm (ti.2.val.val () z v)) := by
  have hSample := Knot036.SelectedOutput.caps_sampleI x d n S hS hAb anchor hn w pos hR D26
    (rate false) (-rate false) (rate true) (-rate true) ti tO a z hz v
  k036_done hSample


theorem incoming_cap_domain (z : E4) : z ∈ (Cap false).atlas.domain () := by
  have hDomain := P043IncomingPhysicalAtlas.full_domain x d n
  have hMem := Eq.mpr (congrArg (fun U : Set E4 => z ∈ U) hDomain) (Set.mem_univ z)
  k036_done hMem


theorem incoming_compact_weight (a : incomingCapBall) (z : E4)
    (hz : z ∈ (ch (.inr (.inl a))).domain) (hg : g ((ch (.inr (.inl a))).projection z) ≠ 0) :
    (CC).weight.val ((ch (.inr (.inl a))).projection z) =
      (Cap false).weight.val ((Cap false).atlas.projection () z) := by
  have hWeight := P043WeightedCompactCapGeometry.incoming_chart_weight
    x d n S hn anchor w hS hphi μ₀ hAb D26 a z hz hg
  k036_done hWeight

#print axioms incoming_pair
#print axioms incoming_cap_domain
#print axioms incoming_compact_weight
end Knot036.Added
