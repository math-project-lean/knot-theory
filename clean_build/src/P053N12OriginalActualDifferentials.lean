import P053N12OriginalActualChannels
import P053N12OriginalChannelDifferential
import P053N12OriginalMinusProducts

/-! Literal five-channel differential and original entire-D0 product.
All local coefficient laws come from the same fixed physical producers.
The first minus block is the entire supplied original D0; the other five
blocks are canonical extensions of the accepted normalized I13 cores.
No arbitrary zero or replacement differential is installed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalActualDifferentials
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043OriginalProductCores P043NativeChannelCores P036OriginalTargetDensity
open P053E29OriginalRoughGraph
open KnotHolonomy.P002I02
open KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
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

attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete


/-- The finite product map has the actual three component values on the
    entire carriers, with the prescribed WithLp 2 norm. -/
def threeMap
    {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {E1 : Bool → Type*} [∀ b, NormedAddCommGroup (E1 b)] [∀ b, NormedSpace ℝ (E1 b)]
    {F0 : Type*} [NormedAddCommGroup F0] [NormedSpace ℝ F0]
    {F1 : Bool → Type*} [∀ b, NormedAddCommGroup (F1 b)] [∀ b, NormedSpace ℝ (F1 b)]
    (f0 : E0 →L[ℝ] F0) (f1 : ∀ b, E1 b →L[ℝ] F1 b) :
    WithLp 2 (E0 × PiLp 2 E1) →L[ℝ] WithLp 2 (F0 × PiLp 2 F1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F0 (PiLp 2 F1)).symm.toContinuousLinearMap.comp
    (((f0.comp (ContinuousLinearMap.fst ℝ E0 (PiLp 2 E1))).prod
      ((P053.RellichPhysicalProducts.physicalSum f1).comp
        (ContinuousLinearMap.snd ℝ E0 (PiLp 2 E1)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E0 (PiLp 2 E1)).toContinuousLinearMap)

private theorem threeMap_fst
    {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {E1 : Bool → Type*} [∀ b, NormedAddCommGroup (E1 b)] [∀ b, NormedSpace ℝ (E1 b)]
    {F0 : Type*} [NormedAddCommGroup F0] [NormedSpace ℝ F0]
    {F1 : Bool → Type*} [∀ b, NormedAddCommGroup (F1 b)] [∀ b, NormedSpace ℝ (F1 b)]
    (f0 : E0 →L[ℝ] F0) (f1 : ∀ b, E1 b →L[ℝ] F1 b)
    (a : WithLp 2 (E0 × PiLp 2 E1)) :
    (threeMap f0 f1 a).fst = f0 a.fst := rfl

private theorem threeMap_snd
    {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {E1 : Bool → Type*} [∀ b, NormedAddCommGroup (E1 b)] [∀ b, NormedSpace ℝ (E1 b)]
    {F0 : Type*} [NormedAddCommGroup F0] [NormedSpace ℝ F0]
    {F1 : Bool → Type*} [∀ b, NormedAddCommGroup (F1 b)] [∀ b, NormedSpace ℝ (F1 b)]
    (f0 : E0 →L[ℝ] F0) (f1 : ∀ b, E1 b →L[ℝ] F1 b)
    (a : WithLp 2 (E0 × PiLp 2 E1)) (side : Bool) :
    (threeMap f0 f1 a).snd side = f1 side (a.snd side) := rfl

local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta)

/-- These are the actual preserved native laws, not new receiving fields. -/
def capLaws (side : Bool) : NativeAdjointLaws (Cap side).atlas (Cap side).atlasLaws
    (Cap side).colour (Cap side).adjoint := by
  cases side
  · exact P043IncomingPhysicalChannel.coefficientLaws
      x d n hn S hS hAb anchor w.B D26 (rate false) (mu false)
  · exact P043OutgoingPhysical.coefficientLaws
      x d n hn S hS hAb anchor w.B D26 (rate true) (mu true)

def closedLaws : NativeAdjointLaws (C).atlas (C).atlasLaws (C).colour (C).adjoint :=
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.laws

def cylinderLaws (side : Bool) : NativeAdjointLaws (D side).atlas (D side).atlasLaws
    (D side).colour (D side).adjoint := by
  cases side
  · exact P043IncomingCylinderChannel.coefficientLaws
      x d n hn S hS hAb anchor w.B D26 (rate false) (mu false)
  · exact P043OutgoingCylinderChannel.coefficientLaws
      x d n hn S hS hAb anchor w.B D26 (rate true) (mu true)

def Pcap (side : Bool) : (Cap side).SourceSpace S.order →L[ℝ] (Cap side).TargetSpace (S.order-1) :=
  P053N12OriginalChannelDifferential.operator (Cap side)
    (capLaws x d n S hS hAb anchor hn w D26 mu side) S.order

def PC : (C).SourceSpace S.order →L[ℝ] (C).TargetSpace (S.order-1) :=
  P053N12OriginalChannelDifferential.operator C
    (closedLaws x d n S hS hAb pos anchor hn w hR hphi mu) S.order

def PD (side : Bool) : (D side).SourceSpace S.order →L[ℝ] (D side).TargetSpace (S.order-1) :=
  P053N12OriginalChannelDifferential.operator (D side)
    (cylinderLaws x d n S hS hAb anchor hn w D26 hphi mu side) S.order

/-- The original full D0 is used without replacement or core restriction. -/
def Pminus (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    MinusSource S Cap →L[ℝ] MinusTarget S Cap :=
  threeMap D0 (Pcap x d n S hS hAb anchor hn w D26 mu)

def Pplus : originalN11PlusSource C D S.order →L[ℝ] originalN11PlusTarget C D (S.order-1) :=
  threeMap (PC x d n S hS hAb pos anchor hn w hR hphi mu)
    (PD x d n S hS hAb anchor hn w D26 hphi mu)

theorem Pminus_retained (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (a : MinusSource S Cap) :
    @WithLp.fst 2 (actualGraphTarget S)
      (PiLp 2 (fun side => (Cap side).TargetSpace (S.order-1)))
      (Pminus (reducible:=reducible) x d n S hS hAb anchor hn w D26 mu D0 a) =
      D0 (@WithLp.fst 2 (actualGraphSource S)
        (PiLp 2 (fun side => (Cap side).SourceSpace S.order)) a) :=
  threeMap_fst (E0:=actualGraphSource S)
    (E1:=fun side => (Cap side).SourceSpace S.order)
    (F0:=actualGraphTarget S)
    (F1:=fun side => (Cap side).TargetSpace (S.order-1))
    D0 (Pcap (reducible:=reducible) x d n S hS hAb anchor hn w D26 mu) a

theorem Pminus_cap (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (a : MinusSource S Cap) (side : Bool) :
    @WithLp.snd 2 (actualGraphTarget S)
      (PiLp 2 (fun side => (Cap side).TargetSpace (S.order-1)))
      (Pminus (reducible:=reducible) x d n S hS hAb anchor hn w D26 mu D0 a) side =
      Pcap (reducible:=reducible) x d n S hS hAb anchor hn w D26 mu side
        (@WithLp.snd 2 (actualGraphSource S)
          (PiLp 2 (fun side => (Cap side).SourceSpace S.order)) a side) :=
  threeMap_snd (E0:=actualGraphSource S)
    (E1:=fun side => (Cap side).SourceSpace S.order)
    (F0:=actualGraphTarget S)
    (F1:=fun side => (Cap side).TargetSpace (S.order-1))
    D0 (Pcap (reducible:=reducible) x d n S hS hAb anchor hn w D26 mu) a side

theorem Pplus_closed (a : originalN11PlusSource C D S.order) :
    (Pplus x d n S hS hAb pos anchor hn w hR D26 hphi mu a).fst =
      PC x d n S hS hAb pos anchor hn w hR hphi mu a.fst :=
  threeMap_fst (PC x d n S hS hAb pos anchor hn w hR hphi mu)
    (PD x d n S hS hAb anchor hn w D26 hphi mu) a

theorem Pplus_cylinder (a : originalN11PlusSource C D S.order) (side : Bool) :
    (Pplus x d n S hS hAb pos anchor hn w hR D26 hphi mu a).snd side =
      PD x d n S hS hAb anchor hn w D26 hphi mu side (a.snd side) :=
  threeMap_snd (PC x d n S hS hAb pos anchor hn w hR hphi mu)
    (PD x d n S hS hAb anchor hn w D26 hphi mu) a side

#print axioms threeMap
#print axioms capLaws
#print axioms closedLaws
#print axioms cylinderLaws
#print axioms Pcap
#print axioms PC
#print axioms PD
#print axioms Pminus
#print axioms Pplus
#print axioms Pminus_retained
#print axioms Pminus_cap
#print axioms Pplus_closed
#print axioms Pplus_cylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalActualDifferentials
