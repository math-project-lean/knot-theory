import RestrictedAxis036
import ConeChange036
import ZeroTags036
import AtlasFrame036
import SurfacePoint036
import AreaChange036
import AxialTransport036
import CoarseLinear036
import TangentAcross036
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
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001


local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

local notation "bq" => motion_last x d n S anchor hn w

open Manifold
open scoped Manifold
open GP031050
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Σx" => OriginalSigma x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S
local instance : ChartedSpace Axis2 (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold I₂ ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance : CompactSpace (Σx) := (GP031067.actual_closed_surface_law x d n S).1

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

local notation "σ" => surface_point x d n S anchor hn w
local notation "ψ" => on_overlap x d n S anchor hn w
local notation "dX" => physical_dx x d n S anchor hn w

def read_normal (V : Σx → Plane) (i : (A).Chart) (u : Axis2) : Axis2 :=
  let y := (σ) i u
  (axisNormalScale ((RR) i (axisBase u)))⁻¹ • planeLast ((dX) i y.val (V y))

private theorem unscale_axis (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (P : Axis2 →L[ℝ] Axis2)
    (v z : Axis2) (he : b • P v = a • z) :
    b⁻¹ • z = P (a⁻¹ • v) := by
  rw [map_smul]
  have h := congrArg (fun w : Axis2 => (a * b)⁻¹ • w) he
  rw [smul_smul,smul_smul,show (a*b)⁻¹*b=a⁻¹ from by field_simp,
    show (a*b)⁻¹*a=b⁻¹ from by field_simp] at h
  exact h.symm

theorem normal_push (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) (v : Plane) :
    let b := axisNormalScale ((RR) i (axisBase u))
    let c := axisNormalScale ((RR) j (axisBase ((ac) i j u)))
    let E := fderiv ℝ ((ψ) i j) (axisBase u)
    c • turnPower n ((bq) i j a u) (planeLast v) = b • planeLast (E v) := by
  have hv := (axis_change_read x d n S anchor hn w i j u hu).1
  have h₁ := (scale_frame x d n S anchor hn w h3 i u hu.1).1
  have h₂ := (scale_frame x d n S anchor hn w h3 j _ hv).1
  have hm := moved_blocks x d n S anchor hn w h3 i j a hi hj u hu ha
  have hc := coarse_linear x d n S anchor hn w h3 i j a hi hj u hu ha
  let M := native_rotation x d n S anchor hn w i j a (axisBase u)
  let D := fderiv ℝ ((A).arrow a) (axisBase u)
  let E := fderiv ℝ ((ψ) i j) (axisBase u)
  let R := (RR) i (axisBase u)
  let T := (RR) j (axisBase ((ac) i j u))
  have hf := congrArg ((RR) j) (axis_lift_read x d n S anchor hn w h3 i j a hi hj u hu ha)
  have he (z : Plane) : T (M z) = D (R z) := by
    have hraw : ((RR) j ((A).arrow a (axisBase u))) (M z) = D (R z) := by
      k036_done rotation_value x d n S anchor hn w i j a (axisBase u) z
    exact (congrArg (fun F : Frame4 => F (M z)) hf.symm).trans hraw
  have ht (z : Axis2) : planeLast (E (axisBase z)) = 0 :=
    (congrArg planeLast (hc.2.2 z)).trans (planeLast_base _)
  k036_bind (branch_cone_change n hn) from_slots
    [axisNormalScale R, axisNormalScale T, h₂.1, D, E, M, R, T, h₁, h₂, he,
      hm.2.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hc.2.1, ht, v]

private theorem dx_at_equal_point {X : Type*} (L K : X → Plane →L[ℝ] Plane)
    (D : TangentMat) (v : Plane) {p q : X} (hp : p = q)
    (h : D (L q v) = K q v) : D (L p v) = K p v := by
  exact hp.symm ▸ h

theorem normal_on_overlap (h3 : 2 < n) (V : Σx → Plane)
    (i j : (A).Chart) (a : (A).Arrow) (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    read_normal x d n S anchor hn w V j ((ac) i j u) =
      turnPower n ((bq) i j a u) (read_normal x d n S anchor hn w V i u) := by
  have hv := (axis_change_read x d n S anchor hn w i j u hu).1
  have h₁ := (scale_frame x d n S anchor hn w h3 i u hu.1).1
  have h₂ := (scale_frame x d n S anchor hn w h3 j _ hv).1
  let y := (σ) i u
  let t := (ac) i j u
  let v := V y
  let b := axisNormalScale ((RR) i (axisBase u))
  let c := axisNormalScale ((RR) j (axisBase t))
  let Q := turnPower n ((bq) i j a u)
  let D := fderiv ℝ ((ψ) i j) (axisBase u)
  have hp := surface_point_val x d n S anchor hn w h3 i u hu.1
  have ht := dx_at_equal_point ((dX) i) ((dX) j) D v hp
    (dx_transition x d n S anchor hn w i j u hu v)
  have h₀ : c • Q (planeLast ((dX) i y.val v)) = b • planeLast (D ((dX) i y.val v)) := by
    k036_done normal_push x d n S anchor hn w h3 i j a hi hj u hu ha ((dX) i y.val v)
  have h₃ := h₀.trans (congrArg (fun p => b • planeLast p) ht)
  have h₄ := unscale_axis b c h₁.1 h₂.1 Q _ _ h₃
  have h₅ : (σ) j t = y := surface_point_change x d n S anchor hn w h3 i j _ hu
  k036_done (congrArg (fun p : Σx => c⁻¹ • planeLast ((dX) j p.val (V p))) h₅).trans h₄
#print axioms read_normal
#print axioms normal_push
#print axioms normal_on_overlap
end Knot036.Chart
end
