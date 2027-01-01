import K036IncomingRetainedTensor
import K036HomComponents
import OutgoingEndpointSymbol
import IncomingEndpointSymbol
import K036CylinderIncoming
import OutgoingReadPair
import K036GapIncoming
import K036GapOutgoing
import AddedFlat
import TargetBackBound
import CapClosedOutside
import OutgoingCapGap
import IncomingCapGap
import PhysicalMixed
import DualColumn
import RetainedClosedGap
import PrimalColumn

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

private theorem assembleLocalColumns {σ τ : Type*}
    [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
    (Q : Excision.Piece σ τ) (U : Set Plane)
    (op : (Plane → Fibre) → Plane → Fibre)
    (putS : LocalL2 →L[ℝ] Q.H) (putT : LocalL2 →L[ℝ] Q.Y)
    (hu : IsOpen U) (hs : ‖putS‖ ≤ 1) (ht : ‖putT‖ ≤ 1)
    (coeff : ∃ (a : FirstMatrix) (b : ZeroMatrix),
      (∀ j, ContDiffOn ℝ ∞ (a j) U) ∧ ContDiffOn ℝ ∞ b U ∧
      ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U, op f z = operate a b f z)
    (primal : ∀ f q : Plane → Fibre, TestIn U f → TestIn U q → EqOn (op f) q U →
      ∃ s : σ, Q.J (Q.src s) = putS (bin f) ∧ Q.D (Q.src s) = putT (bin q))
    (dual : ∀ (a : FirstMatrix) (b : ZeroMatrix),
      (∀ j, ContDiffOn ℝ ∞ (a j) U) → ContDiffOn ℝ ∞ b U →
      (∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U, op f z = operate a b f z) →
      ∀ v, TestIn U v → ∀ s : σ,
        inner ℝ (Q.D (Q.src s)) (putT (bin v)) =
          inner ℝ (Q.J (Q.src s)) (putS (bin (reverseOp a b v)))) :
    ∃ (a : FirstMatrix) (b : ZeroMatrix),
      (∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U, op f z = operate a b f z) ∧
      LocalPair Q U a b putS putT := by
  obtain ⟨a,b,ha,hb,hop⟩ := coeff
  refine ⟨a,b,hop,⟨hu,ha,hb,hs,ht,?_,dual a b ha hb hop⟩⟩
  intro f hf
  have hcmp : EqOn (op f) (operate a b f) U :=
    fun z hz => hop f hf.1.contDiffOn z hz
  obtain ⟨s,hv,hd⟩ := primal f (operate a b f) hf (hf.forward a b hu ha hb) hcmp
  exact ⟨Q.src s,hv,hd⟩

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

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
local notation "src" => srcPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "tgt" => tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "piece" => Knot036.NativeGraph.graphPiece (CC) (P)
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

theorem local_model (i : (A).Chart) :
    ∃ (a : FirstMatrix) (b : ZeroMatrix),
      (∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f ((A).domain i) → ∀ z ∈ (A).domain i,
        (L) i f z = operate a b f z) ∧
      LocalPair (piece) ((A).domain i) a b ((src) i) ((tgt) i) := by
  k036_done k036_call (assembleLocalColumns (piece))
    [(A).domain i, (L) i, (src) i, (tgt) i, (A).domain_open i,
     (src_bound x d n S hS hAb pos anchor hn w hR hphi mu i).2,
     (tgt_bound x d n S hS hAb pos anchor hn w hR hphi mu i).2,
     chart_coefficients x d n S hS hAb pos anchor hn w hR i,
     primal_column x d n S hS hAb pos anchor hn w hR hphi mu i,
     dual_column x d n S hS hAb pos anchor hn w hR hphi mu i]

#print axioms local_model
end Knot036.Chart
end
