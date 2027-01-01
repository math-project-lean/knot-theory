import BlockSign036
import BlockIso036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import PhasePower036
import NaturalFrame036
import ChartRepresentation036
import AreaDomain036
import AreaChange036
import AxialTransport036
import SheetTransport036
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
open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) w.Q.D8.metric
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001


local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

local notation "aq" => motion_first x d n S anchor hn w
local notation "bq" => motion_last x d n S anchor hn w

local notation "slot" => fun i => axialSlot ((channel) i)

private theorem normalPhaseSign (a b c : ℝ) (hab : a = b) (h : b * c = |c|) :
    a * c = |c| := (congrArg (fun t => t * c) hab).trans h

theorem tangent_germ (h3 : 2 < n) (f : (A).Chart → Axis2 → Axis2)
    (hchg : ∀ (i j : (A).Chart) (a : (A).Arrow), (A).sourceChart a = i → (A).targetChart a = j →
      ∀ y ∈ (oa) i j, axisBase y ∈ (A).arrowDomain a →
        f j ((ac) i j y) = (aq) i j a y (f i y))
    (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    phaseCompatible
      (fun z => 1 * (slot) i 1 0 0 z) (fun z => 1 * (slot) i 1 0 1 z)
      (fun z => 1 * (slot) j 1 0 0 z) (fun z => 1 * (slot) j 1 0 1 z)
      (f i) (f j) ((ac) i j) u := by
  have hStepLift := change_lift x d n S anchor hn w i j u hu
  let a := hStepLift.choose
  have hi := hStepLift.choose_spec.1
  have hj := hStepLift.choose_spec.2.1
  have ha := hStepLift.choose_spec.2.2.1
  have nh : ∀ᶠ y in 𝓝 u, y ∈ (oa) i j ∧ axisBase y ∈ (A).arrowDomain a :=
    ((overlap_open x d n S anchor hn w h3 i j).eventually_mem hu).and
      (axisBase_continuous.continuousAt.eventually (((A).arrowDomain_open a).eventually_mem ha))
  have hb := moved_blocks x d n S anchor hn w h3 i j a hi hj u hu ha
  have ht := sheet_transport x d n S anchor hn w h3 i j a hi hj u hu ha
  have he : ∀ᶠ y in 𝓝 u, f j ((ac) i j y) = (aq) i j a y (f i y) :=
    nh.mono (fun y hy => hchg i j a hi hj y hy.1 hy.2)

  have hd := ht.1.differentiableAt (by simp)
  k036_bind phase_plain from_slots
    [(slot) i 1 0 0, (slot) i 1 0 1, (slot) j 1 0 0, (slot) j 1 0 1,
     f i, f j, (ac) i j, (aq) i j a, u, hd, hb.2.2.1, hb.2.2.2.2.1,
     hb.2.2.2.2.2.2.2.2.1, ht.2.2.1, he]

theorem normal_germ (h3 : 2 < n) (f : (A).Chart → Axis2 → Axis2)
    (hchg : ∀ (i j : (A).Chart) (a : (A).Arrow), (A).sourceChart a = i → (A).targetChart a = j →
      ∀ y ∈ (oa) i j, axisBase y ∈ (A).arrowDomain a →
        f j ((ac) i j y) = turnPower n ((bq) i j a y) (f i y))
    (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    phaseCompatible
      (fun z => (n : ℝ) * (slot) i 3 2 0 z) (fun z => (n : ℝ) * (slot) i 3 2 1 z)
      (fun z => (n : ℝ) * (slot) j 3 2 0 z) (fun z => (n : ℝ) * (slot) j 3 2 1 z)
      (f i) (f j) ((ac) i j) u := by
  have hStepLift := change_lift x d n S anchor hn w i j u hu
  let a := hStepLift.choose
  have hi := hStepLift.choose_spec.1
  have hj := hStepLift.choose_spec.2.1
  have ha := hStepLift.choose_spec.2.2.1
  have nh : ∀ᶠ y in 𝓝 u, y ∈ (oa) i j ∧ axisBase y ∈ (A).arrowDomain a :=
    ((overlap_open x d n S anchor hn w h3 i j).eventually_mem hu).and
      (axisBase_continuous.continuousAt.eventually (((A).arrowDomain_open a).eventually_mem ha))
  have hb := moved_blocks x d n S anchor hn w h3 i j a hi hj u hu ha
  have ht := sheet_transport x d n S anchor hn w h3 i j a hi hj u hu ha
  have he : ∀ᶠ y in 𝓝 u, f j ((ac) i j y) = turnPower n ((bq) i j a y) (f i y) :=
    nh.mono (fun y hy => hchg i j a hi hj y hy.1 hy.2)
  have hs : ∀ᶠ y in 𝓝 u, ((bq) i j a y).det * ((bq) i j a y).det = 1 :=
    nh.mono (fun z hz => (moved_blocks x d n S anchor hn w h3 i j a hi hj z hz.1 hz.2).2.2.2.2.2.1)
  have hd := ht.2.1.differentiableAt (by simp)
  have hsign := normalPhaseSign ((bq) i j a u).det ((aq) i j a u).det
    (fderiv ℝ ((ac) i j) u).det hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
  k036_bind phase_power from_slots
    [n, (slot) i 3 2 0, (slot) i 3 2 1, (slot) j 3 2 0, (slot) j 3 2 1,
     f i, f j, (ac) i j, (bq) i j a, u, hd, hb.2.2.2.1, hs, hsign, ht.2.2.2, he]
#print axioms tangent_germ
#print axioms normal_germ
end Knot036.Chart
end
