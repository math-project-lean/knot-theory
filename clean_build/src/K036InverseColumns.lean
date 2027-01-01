import P043OutgoingColumnLinearMap
import K036ForwardSource
import P043SourceLocalInverseOriginalFactoryPrefix
import P043SourceLocalInverseOriginalTensorReadbacks
import P043SourceLocalInverseOriginalCompactCore
import P043SubmoduleLinearConstructor
import P043OriginalColumnScalarTransport
import K036OriginalColumnActions
import K036OriginalColumnLinear
import P043SourceLocalInverseOriginalColumnAssembly
import P043SourceIncomingPhysicalReadPrefix
import P043CanonicalOutgoingColumnRead
import P043InverseOutgoingPhysicalColumn
import P043SourceLocalInversePhysicalEndsAssembly
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043SourceLocalInverseIncomingLinearMapAssembly
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! The whole original source rotation on the literal five N01 channels.
Every summand is a concrete native branch map. Both inverse identities
are proved separately from these definitions; no such identity is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeSource
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043OriginalProductCores P043NativeChannelCores
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
local instance k036BackwardTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=reducible) (mu:=mu)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=mu) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=mu)
local notation "δ" => effectiveRate (reducible:=reducible) (delta:=S.delta)
local notation "A" => OriginalCore S 1 R1
local notation "Caps" => (∀side,(Cap side).SourceCore)
local notation "Cyls" => (∀side,(D side).SourceCore)
local notation "Em" => MinusSourceCore S R1 Cap
local notation "Ep" => PlusSourceCore C D

/-- The fixed zero centre is part of the actual original incoming unit ball. -/
def incomingCenter : incomingCapBall :=
  ⟨0, Metric.mem_ball_self (zero_lt_one : (0 : ℝ) < 1)⟩

def originalBackward : Ep→ₗ[ℝ]A :=
  (P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1).comp
      (LinearMap.fst ℝ (C).SourceCore Cyls)-
    (P043OriginalIncomingPhysicalInverse.sourceLinear
      x d n S hS hAb pos anchor hR tau hn w D26 R1 (δ false) (mu false)).comp
        ((LinearMap.proj false).comp (LinearMap.snd ℝ (C).SourceCore Cyls))-
    (P043OriginalOutgoingPhysicalInverse.sourceLinear
      x d n S hS hAb pos anchor hn w D26 R1 (δ true) (mu true)).comp
        ((LinearMap.proj true).comp (LinearMap.snd ℝ (C).SourceCore Cyls))

def incomingBackward : Ep→ₗ[ℝ](Cap false).SourceCore := by
  let compactColumn : Ep→ₗ[ℝ](Cap false).SourceCore :=
    (P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 incomingCenter).comp
      (LinearMap.fst ℝ (C).SourceCore Cyls)
  let cylinderColumn : Ep→ₗ[ℝ](Cap false).SourceCore :=
    (P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26
      (δ false) (mu false) (δ false) (mu false)).comp
        ((LinearMap.proj false).comp (LinearMap.snd ℝ (C).SourceCore Cyls))
  exact compactColumn + cylinderColumn


def outgoingBackward : Ep→ₗ[ℝ](Cap true).SourceCore := by
  let compactColumn : Ep→ₗ[ℝ](Cap true).SourceCore :=
    (P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26).comp
      (LinearMap.fst ℝ (C).SourceCore Cyls)
  let cylinderColumn : Ep→ₗ[ℝ](Cap true).SourceCore :=
    (P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26
      (δ true) (mu true) (δ true) (mu true)).comp
        ((LinearMap.proj true).comp (LinearMap.snd ℝ (C).SourceCore Cyls))
  exact compactColumn + cylinderColumn


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeSource
