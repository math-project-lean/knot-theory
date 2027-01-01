import SilentPhysicalNatural036
import NaturalFrame036
import ClearSheet036
import ReadTangent036
import AreaDomain036
import SilentSourceParallel036
import FlatActualModelRow036
import ActualRows036
import SilentActualSheet036
import SilentOffIndex036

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

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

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
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "g" => w.Q.D8.metric
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "piece" => Knot036.NativeGraph.graphPiece (CC) (P)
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
local notation "GG" => P026LC.nativeLC (A) (g)

open P053.DeckReconstruction
local notation "B" => (Trivial.neutral (N).D28.native)
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (B)
local notation "hue" => fun i => fun k => colourMatrix (colourPull ((clr) i) ((B).deck i k))


local notation "sheet" => flat_actual_sheet x d n S hS hAb pos anchor hn w hR
local notation "off" => flat_actual_off x d n S hS hAb pos anchor hn w hR
local notation "radiant" => flat_off_total x d n S hS hAb pos anchor hn w hR
local notation "rc" => clear_row x d n S anchor hn w
local notation "bare" => background_four x d n S hS hAb pos anchor hn w hR hphi mu

private theorem guarded_clear_sum (m : ℕ) [NeZero m] (f : ZMod m → ℝ) (r : ℝ)
    (hs : (m:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod m), f k) = r) :
    (m:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod m), f k) = if m = 1 then 0 else r := by
  by_cases h : m = 1
  · exact (order_one_zero m h f).trans (if_pos h).symm
  exact hs.trans (if_neg h).symm

theorem clear_integrand (l : Label (A)) (u : Axis2) :
    ((A).order (patch (A) l) : ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase
      (0:ZMod ((A).order (patch (A) l))), (sheet) l k u) = (rc) l u := by
  let i := patch (A) l
  have hid (k : ZMod ((A).order i)) : (hue) i k = 1 := by
    k036_done no_pull ((clr) i)
  have hs := clear_sum ((A).order i) (factor (A) l) ((RR) i) ((GG) i) ((hue) i) hid u
  k036_bind (guarded_clear_sum ((A).order i)) from_slots
    [fun k : ZMod ((A).order i) => (sheet) l k u,
     rowBase ((A).order i) (axisR ((RR) i) ((GG) i) (axisBase u))
       (factor (A) l (axisBase u)) (axisDet ((RR) i (axisBase u))), hs]

include hphi mu in
theorem clear_orbits (h3 : 2 < n) :
    (radiant) = clear_total x d n S anchor hn w := by
  unfold flat_off_total clear_total
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs := flat_actual_sheet_value x d n S hS hAb pos anchor hn w hR hphi mu h3 l
  have he := clear_integrand x d n S hS hAb pos anchor hn w hR l
  k036_bind (clear_fold ((A).order (patch (A) l)) ((sheet) l) ((off) l) ((rc) l)) from_slots [hs,he]

private theorem replace_clear_total {a b c d : ℝ} (h : a = b + c) (he : c = d) :
    a = b + d := h.trans (congrArg (fun t => b + t) he)

theorem clear_index (h3 : 2 < n) :
    ((piece).D.index : ℝ) = (bare) + clear_total x d n S anchor hn w := by
  have h := (flat_off_index x d n S hS hAb pos anchor hn w hR hphi mu).1
  have he := clear_orbits x d n S hS hAb pos anchor hn w hR hphi mu h3
  k036_done replace_clear_total h he

#print axioms clear_integrand
#print axioms clear_orbits
#print axioms clear_index
end Knot036.Clear
end
