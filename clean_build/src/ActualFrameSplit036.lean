import SymbolTransport036
import FamilyTurns036
import MeridianMetric036
import FixedTrace036
import ClosedFormula
import PhysicalNatural036
import SourceParallel036
import AxisLimit036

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "g" => w.Q.D8.metric

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

theorem original_turn (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0) :
    EqOn ((A).deck i k) (turnBy ((A).order i) k) ((A).domain i) := by
  let I₀ := w.Q.D7.charts.finite.index i
  have h := family_turns x d n hn S w.Q.D7.charts.beta I₀
  k036_bind (h) from_slots [k, hk]

#print axioms original_turn

theorem order_or_one (i : (A).Chart) :
    (A).order i = n ∨ (A).order i = 1 := by
  k036_done family_order x d n hn S w.Q.D7.charts.beta (w.Q.D7.charts.finite.index i)

theorem order_of_nonzero (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0) :
    (A).order i = n := by
  rcases order_or_one x d n S anchor hn w i with h|h
  · exact h
  have he : ∀ n₀ : ℕ, n₀ = 1 → ∀ l : ZMod n₀, l = 0 := by
    rintro _ rfl l
    exact Subsingleton.elim _ _
  exact False.elim (hk (he _ h k))

theorem first_not_zero (n₀ : ℕ) [NeZero n₀] (hn : 2 < n₀) : (1:ZMod n₀) ≠ 0 := by
  rw [← ZMod.val_ne_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  exact one_ne_zero

theorem actual_axis_frame (i : (A).Chart) (hN : 2 < (A).order i)
    (z : Axis2) (hz : axisBase z ∈ (A).domain i) :
    ∃ a, axisFrame ((RR) i (axisBase z)) a := by
  have he := original_turn x d n S anchor hn w i 1 (first_not_zero _ hN)
  have he' := GG29Construction.deckDerivative_eq_fderiv (A) i 1
  have hg := (g).deck_covariant i 1
  k036_bind (fixed_metric ((A).order i) hN)
    from_slots [(A).domain i, (A).domain_open i, (g).tensor i,
      (g).symmetric i, (g).positive i, (A).deck i 1, (A).deckDerivative i 1,
      he, he', hg, z, hz]

#print axioms order_or_one
#print axioms order_of_nonzero
#print axioms first_not_zero
#print axioms actual_axis_frame
end Knot036.Chart
end
