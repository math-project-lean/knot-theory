import BlockSign036
import BlockIso036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import NaturalFrame036
import ChartRepresentation036
import AreaDomain036
import AreaChange036
import AxialTransport036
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

local notation "Bψ" => native_rotation x d n S anchor hn w
local notation "aq" => motion_first x d n S anchor hn w
local notation "bq" => motion_last x d n S anchor hn w

def slotRead (i : (A).Chart) (p q : Fin 4) := pairRead
  (axialSlot ((channel) i) p q 0) (axialSlot ((channel) i) p q 1)
local notation "sv" => slotRead x d n S anchor hn w

private theorem sheetLawAt (K : Connection Plane) (p q v z : Plane)
    (D M H : TangentMat) (hp : p = q) (hv : v = z)
    (h : D + K p v * M = M * H) : D + K q z * M = M * H := by
  subst p v
  exact h

theorem sheet_transport (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    let U := (aq) i j a
    let V := (bq) i j a
    let f := (ac) i j
    let P := fderiv ℝ f u
    ContDiffAt ℝ ∞ U u ∧ ContDiffAt ℝ ∞ V u ∧
    (∀ v z, fderiv ℝ U u v z + (sv) j 1 0 (f u) (P v) • planeTurn (U u z) =
      U u ((sv) i 1 0 u v • planeTurn z)) ∧
    (∀ v z, fderiv ℝ V u v z + (sv) j 3 2 (f u) (P v) • planeTurn (V u z) =
      V u ((sv) i 3 2 u v • planeTurn z)) := by
  have hy := (axis_change_read x d n S anchor hn w i j _ hu).1
  have hφ := axis_lift_read x d n S anchor hn w h3 i j a hi hj u hu ha
  have hB := (native_rotation_smooth x d n S anchor hn w i j a hi hj).contDiffAt
    (((A).arrowDomain_open a).mem_nhds ha)
  have hD := hB.differentiableAt (by simp)
  have h₁ := restrict_smooth planeFirst inclAxis ((Bψ) i j a) u hB
  have h₂ := restrict_smooth planeLast inclNorm ((Bψ) i j a) u hB
  have hStepMoved := moved_blocks x d n S anchor hn w h3 i j a hi hj u hu ha
  have hM := hStepMoved.1
  have hN := hStepMoved.2.1
  let f := (ac) i j
  let P := fderiv ℝ f u
  let B₁ (v : Axis2) := (channel) i (axisBase u) (axisBase v)
  let B₂ (v : Axis2) := (channel) j (axisBase (f u)) (axisBase (P v))
  let M := (Bψ) i j a
  have he (v : Axis2) : fderiv ℝ M (axisBase u) (axisBase v) + B₂ v * M (axisBase u) =
      M (axisBase u) * B₁ v := by
    k036_bind sheetLawAt from_slots
      [(channel) j, (A).arrow a (axisBase u), axisBase (f u),
       fderiv ℝ ((A).arrow a) (axisBase u) (axisBase v), axisBase (P v),
       fderiv ℝ M (axisBase u) (axisBase v), M (axisBase u), B₁ v, hφ,
       change_deriv x d n S anchor hn w h3 i j a hi hj u hu ha v,
       rotation_law x d n S anchor hn w i j a hi hj (axisBase u) ha (axisBase v)]
  have hs := chart_spin_turns x d n S anchor hn w h3 i u hu.1
  have ht := chart_spin_turns x d n S anchor hn w h3 j (f u) hy
  refine ⟨h₁,h₂,?_,?_⟩
  · intro v z
    k036_bind restrict_transition from_slots
      [planeFirst, inclAxis, planeFirst_left, M, B₁ v, B₂ v,
       (sv) i 1 0 u v, (sv) j 1 0 (f u) (P v), u, v, hD, he v, hM,
       (fun y : Axis2 => (hs v y).1), (fun y : Axis2 => (ht (P v) y).1), z]
  · intro v z
    k036_bind restrict_transition from_slots
      [planeLast, inclNorm, planeLast_right, M, B₁ v, B₂ v,
       (sv) i 3 2 u v, (sv) j 3 2 (f u) (P v), u, v, hD, he v, hN,
       (fun y : Axis2 => (hs v y).2), (fun y : Axis2 => (ht (P v) y).2), z]
#print axioms slotRead
#print axioms sheet_transport
end Knot036.Chart
end
