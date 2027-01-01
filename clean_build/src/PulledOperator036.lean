import K036ExplicitApplication
import NeutralOp036
import TestDensity036
import FlatTwoForm036
import WeakClosure036
import FlatOneForm036
import SmoothPrimitive036
import OppositeExact036
import AxisInput036
import ClosedIntersection036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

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
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric

local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Tgt" => (CC).TargetCore


theorem pulled_operator (i : (A).Chart) (s : E4 → (F1) i)
    (z : E4) (hz : z ∈ (A).domain i) :
    (L) i (fun y => (PS) i y (s y)) z =
      (T) i z (project (g) (H) i z (orderedCovariantTensor (Conn) i s z)) := by
  let r : E4 → (F1) i := fun y => (SI) i y ((PS) i y (s y))
  have he : r =ᶠ[𝓝 z] s := by
    filter_upwards [((A).domain_open i).mem_nhds hz] with y hy
    k036_done k036_call (P038Geometry.originalPhysicalSource_inverse_source
      x d n S hS hAb pos anchor hn w.Q hR) [i, y, hy, s y]
  have hh := orderedCovariantTensor_congr_germ (Conn) i r s z he.eq_of_nhds he
  k036_done congrArg (fun v => (T) i z (project (g) (H) i z v)) hh

private theorem scaled_projection_fixed {M : Type*} [TopologicalSpace M]
    (atlas : NativeAtlasData M) (E : atlas.Chart → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    (starData : NativeHodgeTwoData atlas E) (j : atlas.Chart)
    (y : atlas.Model) (hy : y ∈ atlas.domain j)
    (b : NativeAlternating atlas.dimension 2 (E j)) :
    starData.star j y (Real.sqrt 2 • nativeSelfDualProjection atlas E starData j y b) =
      Real.sqrt 2 • nativeSelfDualProjection atlas E starData j y b := by
  have hf := nativeSelfDualProjection_fixed atlas E starData j y hy b
  exact (map_smul (starData.star j y) (Real.sqrt 2)
    (nativeSelfDualProjection atlas E starData j y b)).trans
    (congrArg (fun v : NativeAlternating atlas.dimension 2 (E j) => Real.sqrt 2 • v) hf)

theorem projected_slots (t : Tgt) (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (s : E4 → (F1) i) :
    let u := orderedCovariantTensor (Conn) i s z
    let a := realAlternationLinear 4 2 ((F) i) u
    let d₂ := Real.sqrt 2 • nativeSelfDualProjection (A) (F) (H) i z a
    inner ℝ ((rt) i t z) ((L) i (fun y => (PS) i y (s y)) z) = (HH) i z ^ 2 *
      (inner ℝ (t.1.val i z Fin.elim0) (-metricTrace (g) i z u) +
        (1/2:ℝ) * ∑ k : Fin 2 → Fin 4,
         inner ℝ (t.2.val.val i z (fun j => (RFr) i z (unit (k j))))
           (d₂ (fun j => (RFr) i z (unit (k j))))) := by
  intro u a d₂
  let p : (FT) i := (t.1.val i z,t.2.val.val i z)
  let q₀ : (F0) i := (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (-metricTrace (g) i z u)
  let q : (FT) i := (q₀,d₂)
  have hp : (H).star i z p.2 = p.2 := by k036_done t.2.property i z hz
  have hq : (H).star i z d₂ = d₂ := by
    k036_done k036_call (scaled_projection_fixed (A) (F) (H)) [i, z, hz, a]
  have he := k036_call (target_slots x d n S hS hAb pos anchor hn w hR)
    [i, z, hz, p, q, hp, hq]
  have hr := k036_call (pulled_operator x d n S hS hAb pos anchor hn w hR)
    [i, s, z, hz]
  refine Eq.trans (b := inner ℝ ((rt) i t z) ((T) i z (project (g) (H) i z u))) ?_ ?_
  · k036_done congrArg (inner ℝ ((rt) i t z)) hr
  · k036_done he

#print axioms pulled_operator
#print axioms projected_slots
end Knot036.Coh
end
