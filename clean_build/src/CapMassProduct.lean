import WeightedMass
import K036TargetAllOrders
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import K036PhysicalDiagonals
import PhysicalQuadrant
import IncomingMass
import OutgoingMass

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedSectionVars false
open Set MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.P043OriginalWeight
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open P036OriginalTargetDensity P043GlobalOrderedChannelEnergy

universe u v

private theorem cap_mass_product (D : OriginalNativeAnalyticChannel.{u,v}) (s : D.SourceCore)
    (g : D.Base → ℝ) (hg : Measurable g) (hr : ∀ p, g p ∈ Icc (0 : ℝ) 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hNorm : ‖D.sourceInsertion 0 s‖ = a)
    (hSquare : (∫ p, g p ^ 2 * energy D 1 0 s p ∂D.measure) ≤ b ^ 2) :
    (∫ p, g p * energy D 1 0 s p ∂D.measure) ≤ a * b := by
  have hRead := source_read D 0 s
  have hInsertion := P043ChannelMeasureTransport.source_norm_sq_integral D 0 s
  have hEnergy := congrArg (fun e : D.Base → ℝ => ∫ p, e p ∂D.measure) hRead
  have hMass : (∫ p, energy D 1 0 s p ∂D.measure) = a ^ 2 :=
    hEnergy.trans (hInsertion.symm.trans (congrArg (fun t : ℝ => t ^ 2) hNorm))
  exact (Knot036.Excision.cutoff_mass D.measure (energy D 1 0 s) g a b ha hb
    (energy_integrable D 1 0 s) (energy_nonneg D 1 0 s) hg hr hMass.le hSquare).2

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B (rate false) (μ₀ false)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B (rate true) (μ₀ true)
local notation "oldI" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oldO" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "gI" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "gO" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "closed" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26

def incomingMass (nI : (Cap false).SourceCore) : ℝ :=
  ∫ p, gI p * energy ICap 1 0 (oldI nI) p ∂(ICap).measure

def outgoingMass (nO : (Cap true).SourceCore) : ℝ :=
  ∫ p, gO p * energy OCap 1 0 (oldO nO) p ∂(OCap).measure

theorem incomingMass_nonneg (nI : (Cap false).SourceCore) :
    0 ≤ incomingMass x d n hn S hS hAb anchor w D26 nI :=
  integral_nonneg (fun p =>
    mul_nonneg (Knot036.Quadrant.left x d n S hn anchor w.B p).2.1
      (energy_nonneg ICap 1 0 (oldI nI) p))

theorem outgoingMass_nonneg (nO : (Cap true).SourceCore) :
    0 ≤ outgoingMass x d n hn S hS hAb anchor w D26 nO :=
  integral_nonneg (fun p =>
    mul_nonneg (Knot036.Quadrant.right x d n S hn anchor w.B hS p).2.1
      (energy_nonneg OCap 1 0 (oldO nO) p))


theorem incoming_mass_product (nI : (Cap false).SourceCore) (nO : (Cap true).SourceCore) :
    incomingMass x d n hn S hS hAb anchor w D26 nI ≤
      ‖(Cap false).sourceInsertion 0 nI‖ * ‖(CC).sourceInsertion 0 (closed nI nO)‖ := by
  letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
  have hg : Measurable gI :=
    (P043RotationIncomingCapCutoff.g_smooth x d n S hn anchor w.B).continuous.measurable
  have hRange (p : ActualIncomingNativeCap x d) : gI p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.left x d n S hn anchor w.B p).2
  have hNorm := P043GlobalIncomingEnergy.source_norm
    x d n hn S hS hAb anchor w.B D26 (rate false) (μ₀ false) 0 nI
  have hSquare := incoming_mass x d n hn S hS hAb pos anchor w hR D26 hphi nI nO
  k036_done cap_mass_product ICap (oldI nI) gI hg hRange
    ‖(Cap false).sourceInsertion 0 nI‖ ‖(CC).sourceInsertion 0 (closed nI nO)‖
    (norm_nonneg _) (norm_nonneg _) hNorm.symm hSquare


theorem outgoing_mass_product (nI : (Cap false).SourceCore) (nO : (Cap true).SourceCore) :
    outgoingMass x d n hn S hS hAb anchor w D26 nO ≤
      ‖(Cap true).sourceInsertion 0 nO‖ * ‖(CC).sourceInsertion 0 (closed nI nO)‖ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  have hg : Measurable gO :=
    (P043RotationOutgoingCapCutoff.g_smooth x d n S hn anchor w.B hS).continuous.measurable
  have hRange (p : ActualOutgoingAuxiliaryNativeCap x d n hn) : gO p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.right x d n S hn anchor w.B hS p).2
  have hNorm := P043GlobalOutgoingEnergy.source_norm
    x d n hn S hS hAb anchor w.B D26 (rate true) (μ₀ true) 0 nO
  have hSquare := OutgoingMass.bound x d n S hn anchor w hS hAb pos hR D26 hphi nI nO
  k036_done cap_mass_product OCap (oldO nO) gO hg hRange
    ‖(Cap true).sourceInsertion 0 nO‖ ‖(CC).sourceInsertion 0 (closed nI nO)‖
    (norm_nonneg _) (norm_nonneg _) hNorm.symm hSquare

#print axioms incomingMass_nonneg
#print axioms outgoingMass_nonneg
#print axioms incoming_mass_product
#print axioms outgoing_mass_product
end Knot036.Neck

