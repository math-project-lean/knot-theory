import OutgoingMassRead
import RetainedMassRead
import AddedWeight
import AddedFirst
import NeckPieces
import PhysicalSlots
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import GlobalTargetBack
import PostedDualRead
import SlotSymbol
import CutBySlots
import RawProjection

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4480000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Filter Topology
open scoped Topology ContDiff
namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFiniteJets NativePositiveWeights P043GlobalAddedChartEnergy
open Knot036.Cutoff P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open P026FullBundle P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j:arg => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "enc" j:arg => selectedCoordinates x d n S hS hAb anchor hn (D7 j)
local notation "idx" j:arg => (D7 j).charts.finite.index

variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)


local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "I₀" => w.Q.D7.native
local notation "J" => Normalized809Index x d n S
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "p₀" => (0 : Fin (w.Q.D7.charts.finite.size+1))
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "W" => coreEquiv ((CC).ordered 1).toNativeLinearTransport (CC).weight
local notation "HA" j:arg => selectedHodgeTwo x d n S hn w.Q.g (D7 j) (D8 j) (FA j)
local notation "encA" j:arg => (enc j) (p₀)
/-- The actual section extended from the original finite family to a chart at index zero. -/
def expand (s : (CC).SourceCore) (j : J) :
    NativeCompactCore.Core (D7 j).native (fun k => NativeOrdered 4 1 ((FA j) k))
      ((D29 j).tensor.ordered 1).toNativeLinearTransport :=
  let D := full s
  addedCore x d n S hn anchor w hS hAb pos hR 1 D.value D.smooth
    (fun a y hy v => D.covariant a y hy v) j

local notation "extA" => expand x d n S hS hAb pos anchor hn w hR hphi mu


theorem expand_value (s : (CC).SourceCore) (j : J) (y : E4)
    (hy : y ∈ (D7 j).native.domain (p₀)) (v : Fin 1 → E4) :
    (encA j) ((extA s j).val (p₀) y v) = (full s).value j y v := by
  let D := full s
  k036_done added_core_value x d n S hn anchor w hS hAb pos hR 1 D.value D.smooth
    (fun a z hz u => D.covariant a z hz u) j y hy v


theorem expand_weight (s : (CC).SourceCore) (j : J) (y : E4)
    (hy : y ∈ (D7 j).native.domain (p₀)) (v : Fin 1 → E4) :
    (encA j) ((extA (W s) j).val (p₀) y v) =
      (CC).weight.val ((ch j).projection y) • (full s).value j y v :=
  (expand_value x d n S hS hAb pos anchor hn w hR hphi mu (W s) j y hy v).trans
    (full_weight x d n S hS hAb pos anchor hn w hR hphi mu s j y hy v)


private theorem read_old_first
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
    {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {B : NativeAdjointData A V} {r : ℕ} {R : NativeOrderedTensorData A V B r}
    (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension r (V i))
      R.toNativeLinearTransport)
    (i : A.Chart) (z : A.Model)
    (t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension r (V i))
      R.toNativeLinearTransport)
    (a : NativeOrdered A.dimension (r + 1) (V i))
    (hold : a = orderedCovariantTensorJet (Rq := R) C t 1 i z)
    (hbase : t = s) :
    a = orderedCovariantTensor C i (s.val i) z := by
  subst t
  exact hold.trans (core_jet_one (R := R) C s i z)


theorem expand_old (s : (CC).SourceCore) (j : J)
    (i : (I₀).Chart) (z : E4) :
    orderedCovariantTensorJet (CA j) (extA s j) 1 i.succ z =
      orderedCovariantTensor (CC).connection i (s.val i) z := by
  k036_bind (read_old_first (r := 1) (R := (CC).ordered 1)
      (CC).connection s i z) from_slots [
    P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
      (full s).value (full s).smooth (fun a y hy v => (full s).covariant a y hy v),
    orderedCovariantTensorJet (q := 1) (Rq := (D29 j).tensor.ordered 1)
      (CA j) (extA s j) 1 i.succ z,
    P043GlobalAddedChartEnergy.old_jet x d n S hn anchor w hS hAb pos hR 1
      (full s).value (full s).smooth (fun a y hy v => (full s).covariant a y hy v) j 1 i z,
    P043GlobalSelectedSourceEnergy.full_baseCore_eq x d n S hn anchor w hS hAb pos hR s]

#print axioms expand
#print axioms expand_value
#print axioms expand_weight
#print axioms expand_old
end Knot036.Added
end
