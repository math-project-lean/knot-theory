import K036ExplicitApplication
import LocalPair
import SaturatedSets
import PlainOff
import PostedDerivative
import OriginalProjection
import CapClosedIntegral
import TwelvePrimal
import AtlasRead
import SourceRealize
import PhysicalEscapes
import CapSelectedZero
import TargetRealize
import PhysicalSeven
import PhysicalBoth

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

universe v

private theorem primalColumnRead {M : Type u} [TopologicalSpace M] [T2Space M]
    (A : NativeAtlasData M) (F G : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (R : NativeLinearTransport A F) (T : NativeLinearTransport A G)
    (i : A.Chart) {Y : Type*} (read : F i × G i → Y)
    (lift : A.Model → Fibre → F i × G i) (p q : A.Model → Fibre)
    (b : A.Model → F i × G i) (he : EqOn p q (A.domain i))
    (ret : ∀ z ∈ A.domain i, lift z (p z) = b z) (z : A.Model) :
    read (P038NativePacket.average A (fun j => F j × G j)
      (_root_.P038.NativeProductTransport.transport A F G R T) i b z) =
    read (P038NativePacket.average A F R i (fun y => (lift y (q y)).1) z,
      P038NativePacket.average A G T i (fun y => (lift y (q y)).2) z) := by
  let vq := fun y => lift y (q y)
  have h : EqOn b vq (A.domain i) := fun y hy =>
    (ret y hy).symm.trans (congrArg (lift y) (he hy))
  have hav := P053.DeckReconstruction.average_congr_on_domain A (fun j => F j × G j)
    (_root_.P038.NativeProductTransport.transport A F G R T) i b vq h
  exact congrArg read ((congrFun hav z).trans (collapse_average_pair A F G R T i vq z))

private theorem primalColumnRows {Y : Type*} {a b : Y} (change : a = b)
    {c d : Y} (left : c = a) (right : d = b) : c = d :=
  left.trans (change.trans right.symm)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "field" => primal_field (A) (F) (g) (Conn).coefficient (H)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
local notation "src" => srcPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "tgt" => tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

theorem primal_column (i : (A).Chart) (f q : Plane → Fibre)
    (hf : TestIn ((A).domain i) f) (hq : TestIn ((A).domain i) q)
    (he : EqOn ((L) i f) q ((A).domain i)) :
    ∃ s : (CC).SourceCore, (CC).sourceInsertion 0 s = (src) i (bin f) ∧
      (CC).targetInsertion 0 ((P) s) = (tgt) i (bin q) := by
  let K := tsupport f ∪ tsupport q
  have hc : IsCompact K := IsCompact.union hf.2.1 hq.2.1
  have hu : K ⊆ (A).domain i := union_subset hf.2.2 hq.2.2
  obtain ⟨M,hM,hcM,hU,hG,_⟩ := saturated_enlarge (A) w.Q.D7.laws i K hc hu
  have h0 (z : Plane) (hz : z ∉ M) : f z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hM (Or.inl h)))
  have h1 (z : Plane) (hz : z ∉ M) : q z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hM (Or.inr h)))
  have sourcePost := k036_call (src_realize x d n S hS hAb pos anchor hn w hR hphi mu)
    [i, M, hcM, hU, hG, f, hf.1, h0, bin f, hf.read]
  have targetPost := k036_call (tgt_realize x d n S hS hAb pos anchor hn w hR hphi mu)
    [i, M, hcM, hU, hG, q, hq.1, h1, bin q, hq.read]
  obtain ⟨s,hs,hr,ho⟩ := sourcePost
  obtain ⟨t,ht,hr',ho'⟩ := targetPost
  refine ⟨s,hs,?_⟩
  let a := fun y : E4 => (SI) i y (f y)
  let lift := fun (y : E4) (u : Fibre) =>
    ((continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i y u).1),
      ((inv) i y u).2)
  let read := fun u : (FT) i => (u.1 Fin.elim0, u.2)
  have ha : ContDiffOn ℝ ∞ a ((A).domain i) :=
    (P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i).clm_apply
      hf.1.contDiffOn
  have changeRead := k036_call (primalColumnRead (A) (F0) (F2)
    (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport i read)
    [lift, (L) i f, q, (field) i a, he,
      k036_call (chart_return x d n S hS hAb pos anchor hn w hR) [i, f]]
  have hval : (P) s = t := by
    have supported := k036_call (plain_eq_supported (CC) (BL))
      [i, M, hcM, hU, s, t, ho, ho']
    refine supported ?_
    intro z hz
    have hd := k036_call (posted_derivative x d n S hS hAb pos anchor hn w hR hphi mu)
      [i, s, a, ha, hr, z, hz]
    k036_done primalColumnRows (changeRead z) hd (hr' z)
  k036_done (congrArg ((CC).targetInsertion 0) hval).trans ht

#print axioms primal_column
end Knot036.Chart
end
