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


open NativeFiniteJets NativeInvariantSmoothing
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rs" => srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
local notation "src" => srcPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "tgt" => tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

theorem dual_column (i : (A).Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) ((A).domain i)) (hb : ContDiffOn ℝ ∞ b ((A).domain i))
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f ((A).domain i) → ∀ z ∈ (A).domain i,
      (L) i f z = operate a b f z)
    (v : Plane → Fibre) (hv : TestIn ((A).domain i) v) (s : (CC).SourceCore) :
    inner ℝ ((CC).targetInsertion 0 ((P) s)) ((tgt) i (bin v)) =
      inner ℝ ((CC).sourceInsertion 0 s) ((src) i (bin (reverseOp a b v))) := by
  let U := (A).domain i
  let f := (rs) i s
  have hU := (A).domain_open i
  have hf := src_smooth x d n S hS hAb pos anchor hn w hR hphi mu i s
  have hOp := hL f hf
  have hw := hv.reverse a b hU ha hb
  have hRHS := (src_test x d n S hS hAb pos anchor hn w hR hphi mu i s
    (bin (reverseOp a b v)) (reverseOp a b v) hw.read).2
  have hLHS := (tgt_test x d n S hS hAb pos anchor hn w hR hphi mu i ((P) s)
    (bin v) v hv.read).2
  have hG := plane_adjoint a b f v U hU ha hb hf hv.1 hv.2.1 hv.2.2
  have hEq : (∫ z in U, inner ℝ ((rt) i ((P) s) z) (v z)) =
      ∫ z in U, inner ℝ (operate a b f z) (v z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hD := chart_law x d n S hS hAb pos anchor hn w hR hphi mu i s z hz
    k036_done congrArg (fun t : Fibre => inner ℝ t (v z)) (hD.symm.trans (hOp z hz))
  k036_done hLHS.trans (hEq.trans (hG.trans hRHS.symm))

#print axioms dual_column
end Knot036.Chart
end
