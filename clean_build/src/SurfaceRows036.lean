import GaugeAxes036
import CartanAngles036
import NaturalFrame036
import RawDensity036
import ChartRepresentation036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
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
local notation "GG" => P026LC.nativeLC (A) (g)

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature
local notation "M₀" => fun i => fun y => axisR ((RR) i) ((GG) i) y

local notation "cl" => localCartan x d n S hS hAb pos anchor hn w hR
local notation "fibre" => fun i => fun y => (cl) i y (unit 0) (unit 1)

local notation "J₀" => fun i => fun y => axisDet ((RR) i y)
local notation "obs" => fun i => fun y => formScalar036 ((fibre) i y)

def clear_row (l : Label (A)) (u : Axis2) : ℝ :=
  let i := patch (A) l
  let y := axisBase u
  if (A).order i = 1 then 0 else
    rowBase ((A).order i) ((M₀) i y) (factor (A) l y) ((J₀) i y)

def tangent_row (l : Label (A)) (u : Axis2) : ℝ :=
  let i := patch (A) l
  let y := axisBase u
  if (A).order i = 1 then 0 else
    rowEuler ((M₀) i y) (factor (A) l y) ((J₀) i y)

def normal_row (l : Label (A)) (u : Axis2) : ℝ :=
  let i := patch (A) l
  let y := axisBase u
  if (A).order i = 1 then 0 else
    rowNormal ((A).order i) ((M₀) i y) (factor (A) l y) ((J₀) i y)

def colour_row (l : Label (A)) (u : Axis2) : ℝ :=
  let i := patch (A) l
  let y := axisBase u
  if (A).order i = 1 then 0 else
    rowColour ((obs) i y) (factor (A) l y)

theorem order_one_zero (j : ℕ) [NeZero j] (hj : j = 1) (f : ZMod j → ℝ) :
    (j:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod j), f k) = 0 := by
  subst j
  have hh : Finset.univ.erase (0 : ZMod 1) = ∅ := by
    ext k
    simp [Subsingleton.elim k (0:ZMod 1)]
  rw [hh,Finset.sum_empty,mul_zero]

private theorem surface_axis_det_pos (R : Frame4)
    (hf : ∃ a, axisFrame R a) (hp : 0 < LinearMap.det R.toLinearEquiv.toLinearMap) :
    0 < axisDet R := by
  have hd : 0 < (planeMatrix R.toContinuousLinearMap).det := by
    rw [frame_det_matrix]
    exact hp
  exact (axis_factor R hf.choose hf.choose_spec hd).1

theorem axis_jacobian_pos (i : (A).Chart) (hO : 2 < (A).order i)
    (u : Axis2) (hy : axisBase u ∈ (A).domain i) :
    0 < (J₀) i (axisBase u) := by
  have hf := actual_axis_frame x d n S anchor hn w i hO u hy
  have hp := (actual_jacobian x d n S anchor hn w.Q i (axisBase u) hy).1
  k036_bind (surface_axis_det_pos ((RR) i (axisBase u))) from_slots [hf, hp]

#print axioms clear_row
#print axioms tangent_row
#print axioms normal_row
#print axioms colour_row
#print axioms order_one_zero
#print axioms axis_jacobian_pos
end Knot036.Chart
end
