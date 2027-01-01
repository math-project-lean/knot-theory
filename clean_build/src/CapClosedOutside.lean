import K036ExplicitApplication
import OutsideRule
import CapClosedIntegral
import PhysicalEscapes
import CapSelectedZero
import PhysicalSeven

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 12288

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
  Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre Geometry.GG41Original GG28Construction
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P043NativeChannelCores P037SameWitness
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingOriginalCap P037Postings
open P037OriginalFlat P043RotationNativeCoordinates P043RotationNativeLocalField NativeFiniteJets
open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential Knot036.Atlas
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809 (incoming949Chart)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Gtarget" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "Pt" => ActualTwoCapAttachment x d S.completion
local notation "A" => w.Q.D7.native
local notation "enc" i => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
local notation "g" => gC x d n S hn anchor w.B

private theorem outside_closed_set (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (ti : (Cap false).TargetCore) (tO : (Cap true).TargetCore) (U : Set Pt)
    (hU : IsClosed U)
    (hI : ∀ p ∉ U, p ∈ tsupport g → p ∈ range Inc → si = 0 ∧ ti = 0)
    (hO : ∀ p ∉ U, p ∈ tsupport g → p ∈ range Out → so = 0 ∧ tO = 0) :
    ∀ p ∉ U, P043ChannelMeasureTransport.targetEnergy CC 0
      (nativeCore CC closedBL (k036_call (runLinear G) [(si,so)]) -
        (show (CC).TargetCore from k036_call (runLinear G₀) [(ti,tO)])) p = 0 := by
  let s : (CC).SourceCore := k036_call (runLinear G) [(si,so)]
  let t : (CC).TargetCore := k036_call (runLinear G₀) [(ti,tO)]

  have he : ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ U →
      s.val j z = 0 ∧ Knot036.Cutoff.observe CC j z t = 0 := by
    intro j z hz hp
    k036_bind (cap_selected_zero x d n hn S hS hAb pos anchor w hR D26 hphi)
      from_slots [si,so,ti,tO,j,z,hz,hI ((A).projection j z) hp,hO ((A).projection j z) hp]
  k036_bind (Knot036.Cutoff.outside_rule CC) from_slots [closedBL,s,t,U,hU,he]

theorem incoming_closed_outside (s : (Cap false).SourceCore) (t : (Cap false).TargetCore) :
    ∀ p ∉ range Inc, P043ChannelMeasureTransport.targetEnergy CC 0
      (nativeCore CC closedBL (k036_call (runLinear G) [(s,(0 : (Cap true).SourceCore))]) -
        (show (CC).TargetCore from k036_call (runLinear G₀) [(t,(0 : (Cap true).TargetCore))])) p = 0 := by
  let U := P043RotationActualCapSupports.incomingSet x d n S hn anchor w.B
  have hClosed : IsClosed U :=
    (P043RotationActualCapSupports.incomingSet_compact x d n S hn anchor w.B).isClosed
  let zs : (Cap true).SourceCore := 0
  let zt : (Cap true).TargetCore := 0
  have hi : ∀ p ∉ U, p ∈ tsupport g → p ∈ range Inc → s = 0 ∧ t = 0 :=
    fun _ hp hSupp hInc => (hp ⟨hSupp,hInc⟩).elim
  have ho : ∀ p ∉ U, p ∈ tsupport g → p ∈ range Out → zs = 0 ∧ zt = 0 :=
    fun _ _ _ _ => ⟨rfl,rfl⟩
  have h := k036_call (outside_closed_set x d n hn S hS hAb pos anchor w hR D26 hphi)
    [s,zs,t,zt,U,hClosed,hi,ho]
  intro p hp
  have hu : p ∉ U := fun hU => hp hU.2
  k036_bind (h) from_slots [p,hu]


theorem outgoing_closed_outside (s : (Cap true).SourceCore) (t : (Cap true).TargetCore) :
    ∀ p ∉ range Out, P043ChannelMeasureTransport.targetEnergy CC 0
      (nativeCore CC closedBL (k036_call (runLinear G) [((0 : (Cap false).SourceCore),s)]) -
        (show (CC).TargetCore from k036_call (runLinear G₀) [((0 : (Cap false).TargetCore),t)])) p = 0 := by
  let U := P043RotationActualCapSupports.outgoingSet x d n S hn anchor w.B
  have hClosed : IsClosed U :=
    (P043RotationActualCapSupports.outgoingSet_compact x d n S hn anchor w.B).isClosed
  let zs : (Cap false).SourceCore := 0
  let zt : (Cap false).TargetCore := 0
  have hi : ∀ p ∉ U, p ∈ tsupport g → p ∈ range Inc → zs = 0 ∧ zt = 0 :=
    fun _ _ _ _ => ⟨rfl,rfl⟩
  have ho : ∀ p ∉ U, p ∈ tsupport g → p ∈ range Out → s = 0 ∧ t = 0 :=
    fun _ hp hSupp hOut => (hp ⟨hSupp,hOut⟩).elim
  have h := k036_call (outside_closed_set x d n hn S hS hAb pos anchor w hR D26 hphi)
    [zs,s,zt,t,U,hClosed,hi,ho]
  intro p hp
  have hu : p ∉ U := fun hU => hp hU.2
  k036_bind (h) from_slots [p,hu]

#print axioms incoming_closed_outside
#print axioms outgoing_closed_outside
end Knot036.Neck


end
