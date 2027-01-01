import K036DeepInput
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

namespace Knot036.PairProduct

theorem both (A I O V W : Type*)
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup I] [Module ℝ I] [AddCommGroup O] [Module ℝ O]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (G0 : A →ₗ[ℝ] I) (G1 : A →ₗ[ℝ] O)
    (A0 : I →ₗ[ℝ] A) (A1 : O →ₗ[ℝ] A)
    (F0 : V →ₗ[ℝ] I) (F1 : W →ₗ[ℝ] O)
    (P0 : I →ₗ[ℝ] V) (P1 : O →ₗ[ℝ] W)
    (s : I × O) (hyp1 : G0 (A1 s.2) = 0)
    (hyp2 : G0 (A0 s.1) + F0 (P0 s.1) = s.1) (hyp3 : G1 (A0 s.1) = 0)
    (hyp4 : G1 (A1 s.2) + F1 (P1 s.2) = s.2) :
    G0.prod G1 ((A0.comp (LinearMap.fst ℝ I O) + A1.comp (LinearMap.snd ℝ I O)) s) +
    F0.prodMap F1 (P0.prodMap P1 s) = s := by
  apply Prod.ext
  · change G0 (A0 s.1+A1 s.2)+F0 (P0 s.1)=s.1
    have hAdd := (G0).map_add (A0 s.1) (A1 s.2)
    have hCross := hyp1
    have hClear := (congrArg (fun value : I => G0 (A0 s.1)+value) hCross).trans (add_zero _)
    have hRead := congrArg (fun value : I => value+F0 (P0 s.1)) (hAdd.trans hClear)
    exact hRead.trans (hyp2)
  · change G1 (A0 s.1+A1 s.2)+F1 (P1 s.2)=s.2
    have hAdd := (G1).map_add (A0 s.1) (A1 s.2)
    have hCross := hyp3
    have hClear := (congrArg (fun value : O => value+G1 (A1 s.2)) hCross).trans (zero_add _)
    have hRead := congrArg (fun value : O => value+F1 (P1 s.2)) (hAdd.trans hClear)
    exact hRead.trans (hyp4)

end Knot036.PairProduct

section K036ReusedSlice0

/-! Original helper P043RotationMixedAlgebra; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The remaining mixed equations are consequences of the actual branch
diagonals and the two geometrically proved mixed equations. All maps are
the unchanged original compact, cap and cylinder maps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationMixedAlgebra
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (di mi dout mout : ℝ) (a0 : incomingCapBall)
local instance physicalPairTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "A" => OriginalCore S 1 R1
local notation "B" => P043RotationCompactCaps.CapPair x d n S hS hAb anchor hn w D26
local notation "C" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
local notation "DI" => (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 di mi).SourceCore
local notation "DO" => (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 dout mout).SourceCore
local notation "D" => DI×DO
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Cg" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Bc" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a0
local notation "Oc" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G0" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi
local notation "G1" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 dout mout
local notation "A0" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi
local notation "A1" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 dout mout
local notation "F0" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 di mi di mi
local notation "F1" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 dout mout dout mout
local notation "P0" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 di mi di mi
local notation "P1" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 dout mout dout mout

def toCylinders : A→ₗ[ℝ]D := (G0).prod G1
def fromCylinders : D→ₗ[ℝ]A :=
  (A0).comp (LinearMap.fst ℝ DI DO)+(A1).comp (LinearMap.snd ℝ DI DO)
def capsForward : B→ₗ[ℝ]D := (F0).prodMap F1
def capsBackward : D→ₗ[ℝ]B := (P0).prodMap P1
def compactBackward : C→ₗ[ℝ]B := (Bc).prod Oc

local notation "G" => toCylinders x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi dout mout
local notation "Gi" => fromCylinders x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi dout mout
local notation "F" => capsForward x d n S hS hAb anchor hn w D26 di mi dout mout
local notation "Fi" => capsBackward x d n S hS hAb anchor hn w D26 di mi dout mout
local notation "Bg" => compactBackward x d n S hS hAb pos anchor hR hn w D26 a0

private theorem half_in_thirds (r : ℝ) (hr : 0<r) : r/3<r/2 ∧ r/2<2*r/3 := by
  constructor <;> linarith

/-- An actual attachment time used only to test the opposite end. -/
def proofTime : capAttachmentTimeOpen x d :=
  P037BandPoints.bandAttachmentTime x d n hn S anchor w.B
    ⟨w.B.gamma/2, half_in_thirds w.B.gamma w.B.gamma_pos⟩

/-- The fixed incoming centre used only by the compact injectivity test. -/
def proofCenter : incomingCapBall := ⟨0, Metric.mem_ball_self (zero_lt_one : (0 : ℝ)<1)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationMixedAlgebra

end
end SourceAssemblyPart3

end K036ReusedSlice0
