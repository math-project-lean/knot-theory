import TransferGraph
import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import SlotMove
import NaturalLine
import CoreArrow
import PostedInputs
import CalibratedInverse
import ChartBalance
import GridIsometry
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import ReferenceCount
import OriginalTargetTail
import RecoverAlternating
import SourcePosting
import TargetPosting
import WeightChart
import NativePairNorm
import PrimalAverage
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 11200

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
open Geometry.GG02 Geometry.GG26CanonicalFibre
open P036OriginalTargetDensity P037SameWitness NativeFiniteJets

universe u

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

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "A" => w.Q.D7.native
local notation "F" => GG28Construction.selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "B" => (N).D28.native
local notation "c" => (Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q).coefficient
local notation "R0" => (N).D29.tensor.ordered 0
local notation "Ra" => (N).D29.tensor.alternating 2
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R0).toNativeLinearTransport (Ra).toNativeLinearTransport
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi mu
local notation "D" => Knot036.NativeGraph.plain (CC) (BL)


theorem posted_derivative (i : (A).Chart) (s : (CC).SourceCore)
    (f : E4 → NativeOrdered 4 1 ((F) i)) (hf : ContDiffOn ℝ ∞ f ((A).domain i))
    (hs : s.val i = P038NativePacket.average (A) (fun j => NativeOrdered 4 1 ((F) j))
      ((CC).ordered 1).toNativeLinearTransport i f)
    (z : E4) (hz : z ∈ (A).domain i) :
    let a := P038NativePacket.average (A) (FT) (RT) i (primal_field (A) (F) (g) (c) (H) i f) z
    (((D) s).1.val i z Fin.elim0, ((D) s).2.val.val i z) = (a.1 Fin.elim0, a.2) := by
  let out := P038NativePacket.average (A) (FT) (RT) i (primal_field (A) (F) (g) (c) (H) i f) z
  let read (a : (FT) i) := (a.1 Fin.elim0, a.2)
  let op (p : E4 → (F1) i) := primal_field (A) (F) (g) (c) (H) i p z
  have hCd (k : ZMod ((A).order i)) (v : E4) (a : (F) i) :
      (B).deck i k ((c) i z v a) =
        (c) i ((A).deck i k z) ((A).deckDerivative i k z v) ((B).deck i k a) := by
    have hDeck := (N).D30.deck i k z hz v a
    first
    | k036_done hDeck.symm
    | rw [(N).D28.native_eq]
      simpa only [(N).D30.prescribed] using hDeck.symm
  have hH : NativeHodgeTwoLaws (A) (F) (B)
      (GG29Construction.alternatingData (A) (F) (B) 2) (H) := by
    k036_done P030ExactHodge.originalSelectedHodgeLaws x d n S hS hAb pos anchor hn w.Q hR
  have hSmooth (a : (A).Arrow) : ContDiffOn ℝ ∞
      ((GG29Construction.orderedData (A) (F) (B) 1).toNativeLinearTransport.overlap a)
      ((A).arrowDomain a) := by
    k036_done P038NativePacketOriginal.original_ordered_overlap_smooth
      x d n S hS hAb pos anchor hn w.Q hR 1 a
  have hAverage := primal_average (A) w.Q.D7.laws (F) (B) (BL) (g) (c) (H) hH hSmooth
    i z hz f hf hCd
  have hPost : op (s.val i) = out := by
    have hOp := congrArg op hs
    k036_done hOp.trans hAverage
  have hEval : read (op (s.val i)) =
      Knot036.Cutoff.project (g) (H) i z
        (orderedCovariantTensor ((CC).connection) i (s.val i) z) := by
    k036_done Eq.refl (read (op (s.val i)))
  have hPlain := Knot036.NativeGraph.plain_read (CC) (BL) s i z hz
  have hPosted := congrArg read hPost
  k036_done hPlain.trans (hEval.symm.trans hPosted)

#print axioms posted_derivative
end Knot036.Chart
