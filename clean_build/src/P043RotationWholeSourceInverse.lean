import P043RotationWholeSourceMaps
import K036PhysicalReturn
import K036WholeSourceBlock
set_option linter.unusedSectionVars false
set_option maxErrors 1 -- P043_WHOLE_SOURCE_REPORTING_ONLY

/-! Both inverse identities for the literal whole original source maps.
Every component equation is supplied by the actual original geometry. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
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
open KnotHolonomy.P043OriginalWeight KnotHolonomy.P043RotationBlockAlgebra
private theorem splitLinearImage (U V : Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V) (a b : U) (c : V)
    (h : f (a+b) = c) : f a + f b = c :=
  (f.map_add a b).symm.trans h

private abbrev sourceEquivOfInverse (U V : Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V) (g : V →ₗ[ℝ] U)
    (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) : U ≃ₗ[ℝ] V where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr
  map_add' := f.map_add
  map_smul' := f.map_smul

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
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
attribute [local instance] k036BackwardTopology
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
local notation "Em" => MinusSourceCore S R1 Cap
local notation "Ep" => PlusSourceCore C D
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Cg" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Bc" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 incomingCenter
local notation "Oc" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26
local notation "Gi" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 (δ false) (mu false)
local notation "Go" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 (δ true) (mu true)
local notation "Ai" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 (δ false) (mu false)
local notation "Ao" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 (δ true) (mu true)
local notation "Fi" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 (δ false) (mu false) (δ false) (mu false)
local notation "Fo" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 (δ true) (mu true) (δ true) (mu true)
local notation "Pi" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 (δ false) (mu false) (δ false) (mu false)
local notation "Po" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 (δ true) (mu true) (δ true) (mu true)
local notation "Original" => OriginalCore S 1 R1
local notation "MapF" => R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "MapB" => Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "ReadFCompact" => R_compact x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "ReadFIncoming" => R_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "ReadFOutgoing" => R_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "ReadBOriginal" => Rinv_original x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "ReadBIncoming" => Rinv_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "ReadBOutgoing" => Rinv_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1

theorem original_mixed_pair (bi : (Cap false).SourceCore) (bo : (Cap true).SourceCore) :
    Af (Cg (bi,bo))=Ai (Fi bi)+Ao (Fo bo) := by
  p053_kernel_application (P043RotationMixedAlgebra.original_from_caps
    x d n S hS hAb pos anchor hR tau hn w D26 R1
    (δ false) (mu false) (δ true) (mu true)) [(bi,bo)]

theorem compact_mixed_pair (di : (D false).SourceCore) (do_ : (D true).SourceCore) :
    Cf (Ai di)+Cf (Ao do_)=Cg (Pi di,Po do_) := by
  p053_kernel_application (splitLinearImage Original (C).SourceCore)
    [Cf, Ai di, Ao do_, Cg (Pi di, Po do_),
     P043RotationMixedAlgebra.compact_from_cylinders
       x d n S hS hAb pos anchor hR tau hn w D26 R1
       (δ false) (mu false) (δ true) (mu true) incomingCenter (di,do_)]

theorem Rinv_R (s : Em) :
    Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
      (R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 s)=s := by
  p053_kernel_application (Knot036.SourceBlocks.left ℝ Original (C).SourceCore
    (fun i : Bool => (Cap i).SourceCore) (fun i : Bool => (D i).SourceCore))
    [Cf, Cg, Af, Gi, Go, Ai, Ao, Fi, Fo, Pi, Po, Bc, Oc, MapF, MapB,
     ReadFCompact, ReadFIncoming, ReadFOutgoing, ReadBOriginal, ReadBIncoming, ReadBOutgoing, s,
     (P043RotationOriginalDiagonal.diagonal x d n S hS hAb pos anchor hR tau hn w D26 R1
        (δ false) (mu false) (δ true) (mu true) s.1),
     (original_mixed_pair (reducible := reducible) x d n S hS hAb pos anchor hn w hR tau D26 mu R1 (s.2 false) (s.2 true)),
     (P043RotationCapDiagonals.incoming x d n S hS hAb anchor hn w pos hR D26
          (δ false) (mu false) (δ true) (mu true) (s.2 false) (s.2 true) incomingCenter),
     (P043RotationIncomingMixed.cap_from_original x d n S hS hAb pos anchor hR tau hn w D26 R1
          (δ false) (mu false) incomingCenter s.1),
     (P043RotationCapDiagonals.outgoing x d n S hS hAb anchor hn w pos hR D26
          (δ false) (mu false) (δ true) (mu true) (s.2 false) (s.2 true)),
     (P043RotationOutgoingMixed.cap_from_original x d n S hS hAb pos anchor hn w hR D26 R1
          (δ true) (mu true) s.1)]

theorem R_Rinv (s : Ep) :
    R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
      (Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 s)=s := by
  p053_kernel_application (Knot036.SourceBlocks.right ℝ Original (C).SourceCore
    (fun i : Bool => (Cap i).SourceCore) (fun i : Bool => (D i).SourceCore))
    [Cf, Cg, Af, Gi, Go, Ai, Ao, Fi, Fo, Pi, Po, Bc, Oc, MapF, MapB,
     ReadFCompact, ReadFIncoming, ReadFOutgoing, ReadBOriginal, ReadBIncoming, ReadBOutgoing, s,
     (P043RotationCompactDiagonal.core_diagonal x d n S hS hAb anchor hn w pos hR D26 R1 s.1 incomingCenter),
     (compact_mixed_pair x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 (s.2 false) (s.2 true)),
     (P043RotationCylinderDiagonals.Incoming.diagonal x d n S hS hAb pos anchor hR tau hn w D26 R1
          (δ false) (mu false) (s.2 false)),
     (P043RotationIncomingMixed.cylinder_from_compact x d n S hS hAb pos anchor hR tau hn w D26 R1
          (δ false) (mu false) incomingCenter s.1),
     (P043RotationOriginalCrossEnds.Incoming.after_outgoing x d n S hS hAb pos anchor hR tau hn w D26 R1
          (δ false) (mu false) (δ true) (mu true) (s.2 true)),
     (P043RotationCylinderDiagonals.Outgoing.diagonal x d n S hS hAb pos anchor hn w D26 R1
          (δ true) (mu true) (s.2 true)),
     (P043RotationOutgoingMixed.cylinder_from_compact x d n S hS hAb pos anchor hn w hR D26 R1
          (δ true) (mu true) s.1),
     (P043RotationOriginalCrossEnds.Outgoing.after_incoming x d n S hS hAb pos anchor hR tau hn w D26 R1
          (δ false) (mu false) (δ true) (mu true) (s.2 false))]

def coreEquivalence : Em≃ₗ[ℝ]Ep := by
  p053_kernel_application (sourceEquivOfInverse Em Ep)
    [MapF, MapB,
     Rinv_R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1,
     R_Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1]

#print axioms Rinv_R
#print axioms R_Rinv
#print axioms coreEquivalence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeSource
