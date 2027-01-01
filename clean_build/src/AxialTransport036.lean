import BlockSign036
import BlockIso036
import NativeRotation036
import SpinTurns036
import NaturalFrame036
import ChartRepresentation036
import AreaDomain036
import AreaChange036
import AxisLC036
import SurfaceRows036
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
local notation "turn" => fun i => turnBy ((A).order i)

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001


local notation "au" => axis_domain x d n S anchor hn w
local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

local notation "Bψ" => native_rotation x d n S anchor hn w
local notation "aq" => motion_first x d n S anchor hn w
local notation "bq" => motion_last x d n S anchor hn w

private theorem movedFrameBlocks (R : Frame4) (F : Plane → Frame4) (p q : Plane)
    (D M : TangentMat) (T : Axis2 →L[ℝ] Axis2)
    (hr : 0 < axisDet R) (hq : 0 < axisDet (F q))
    (hR : ∃ b, axisFrame R b) (hF : ∃ c, axisFrame (F q) c)
    (hp : p = q) (he : ∀ v, F p (M v) = D (R v))
    (hP : ∀ v, D (axisBase v) = axisBase (T v))
    (ho : (∀ v z, inner ℝ (M v) (M z) = inner ℝ v z) ∧ 0 < M.det) :
    let U := firstBlock M
    let V := lastBlock M
    let r := firstBlock R.toContinuousLinearMap
    let s := firstBlock (F q).toContinuousLinearMap
    (∀ z, M (axisBase z) = axisBase (U z)) ∧
      (∀ z, M (axisNorm z) = axisNorm (V z)) ∧ (∀ z, ‖U z‖ = ‖z‖) ∧ (∀ z, ‖V z‖ = ‖z‖) ∧
      U.det * U.det = 1 ∧ V.det * V.det = 1 ∧ V.det = U.det ∧
      T.det ≠ 0 ∧ U.det * T.det = |T.det| ∧ s.comp U = T.comp r := by
  subst p
  obtain ⟨b,hb⟩ := hR
  obtain ⟨c,hc⟩ := hF
  obtain ⟨h₁,h₂⟩ := frame_conjugation R (F q) D M T b c hb hc he hP
  obtain ⟨hn₀,hn₁,hn₂,hD,hD'⟩ := blocks_iso M ho.1 h₁
  obtain ⟨hJ,hsgn⟩ := sign_block R (F q) M T hr hq h₂ hD
  exact ⟨h₁,hn₀,hn₁,hn₂,hD,hD',blocks_sign M h₁ ho.2 hD hD',hJ,hsgn,h₂⟩

theorem moved_blocks (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    let M := (Bψ) i j a (axisBase u)
    let U := (aq) i j a u
    let V := (bq) i j a u
    let T := fderiv ℝ ((ac) i j) u
    let r := firstBlock (((RR) i (axisBase u)).toContinuousLinearMap)
    let s := firstBlock (((RR) j (axisBase ((ac) i j u))).toContinuousLinearMap)
    (∀ z, M (axisBase z) = axisBase (U z)) ∧
      (∀ z, M (axisNorm z) = axisNorm (V z)) ∧ (∀ z, ‖U z‖ = ‖z‖) ∧ (∀ z, ‖V z‖ = ‖z‖) ∧
      U.det * U.det = 1 ∧ V.det * V.det = 1 ∧ V.det = U.det ∧
      T.det ≠ 0 ∧ U.det * T.det = |T.det| ∧ s.comp U = T.comp r := by
  have hv := (axis_change_read x d n S anchor hn w i j _ hu).1
  have ho (k : (A).Chart) (hk : (A).order k ≠ 1) : 2 < (A).order k := by
    rw [(order_or_one x d n S anchor hn w k).resolve_right hk]
    exact h3
  have hs := ho i hu.1.2
  have ht := ho j hv.2
  let y := (ac) i j u
  k036_bind movedFrameBlocks from_slots
    [(RR) i (axisBase u), (RR) j, (A).arrow a (axisBase u), axisBase y,
     fderiv ℝ ((A).arrow a) (axisBase u), (Bψ) i j a (axisBase u), fderiv ℝ ((ac) i j) u,
     axis_jacobian_pos x d n S anchor hn w i hs u hu.1.1,
     axis_jacobian_pos x d n S anchor hn w j ht y hv.1,
     actual_axis_frame x d n S anchor hn w i hs u hu.1.1,
     actual_axis_frame x d n S anchor hn w j ht y hv.1,
     axis_lift_read x d n S anchor hn w h3 i j a hi hj u hu ha,
     rotation_value x d n S anchor hn w i j a (axisBase u),
     change_deriv x d n S anchor hn w h3 i j a hi hj u hu ha,
     rotation_ortho x d n S anchor hn w i j a hi hj (axisBase u) ha]

theorem chart_spin_turns (h3 : 2 < n) (i : (A).Chart)
    (u : Axis2) (hu : u ∈ (au) i) (v z : Axis2) :
    let Y := (channel) i
    Y (axisBase u) (axisBase v) (axisBase z) =
      axisBase (pairRead (axialSlot Y 1 0 0) (axialSlot Y 1 0 1) u v • planeTurn z) ∧
    Y (axisBase u) (axisBase v) (axisNorm z) =
      axisNorm (pairRead (axialSlot Y 3 2 0) (axialSlot Y 3 2 1) u v • planeTurn z) := by
  have ho : 2 < (A).order i := by
    rw [(order_or_one x d n S anchor hn w i).resolve_right hu.2]
    exact h3
  let δ := (turn) i 1
  let J := (channel) i (axisBase u)
  have d₀ := actual_frames x d n S anchor hn w i
  have haxis := actual_axis_frame x d n S anchor hn w i ho
  have ht := turn_matrix ((A).order i) 1
  have hc : δ * J (axisBase v) = J (axisBase v) * δ := by
    have ha := axis_lc_invariant x d n S anchor hn w i ho u hu.1 v
    k036_done sheet_frame_parallel d₀.domain d₀.fr haxis δ _ _ ht ((GG) i) u hu.1 v ha
  have hcos := turn_lt (1 : ZMod ((A).order i)) (first_not_zero _ ho)
  k036_done spin_turns ((channel) i) δ _ _ ht hcos u v (d₀.skew _ hu.1 (axisBase v)) hc z
#print axioms moved_blocks
#print axioms chart_spin_turns
end Knot036.Chart
end
