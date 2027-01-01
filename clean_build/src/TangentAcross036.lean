import RestrictedAxis036
import ZeroTags036
import AtlasFrame036
import SurfacePoint036
import AxialTransport036
import TangentPush036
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


local notation "au" => axis_domain x d n S anchor hn w
local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

local notation "aq" => motion_first x d n S anchor hn w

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
local notation "Dσ" => surface_deriv x d n S anchor hn w

theorem axis_order_at (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    2 < (A).order i := by
  exact lt_of_lt_of_eq h3 ((order_or_one x d n S anchor hn w i).resolve_right hu.2).symm

private theorem measured_axis_frame (R : Frame4) (h : ∃ a, axisFrame R a) :
    axisFrame R (axisNormalScale R) := by
  obtain ⟨a,ha⟩ := h
  exact (normalScale_read R a ha).symm ▸ ha

theorem scale_frame (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    let R := (RR) i (axisBase u)
    axisFrame R (axisNormalScale R) ∧ 0 < axisDet R := by
  have ho := axis_order_at x d n S anchor hn w h3 i u hu
  exact ⟨measured_axis_frame _ (actual_axis_frame x d n S anchor hn w i ho u hu.1),
    axis_jacobian_pos x d n S anchor hn w i ho u hu.1⟩

def read_tangent (V : Σx → Axis2) (i : (A).Chart) (u : Axis2) : Axis2 :=
  axisCoframe ((RR) i (axisBase u)) ((Dσ) i ((σ) i u) (V ((σ) i u)))

private theorem tangent_coframe_change (R S : Frame4) (U T : Axis2 →L[ℝ] Axis2)
    (hr : axisFrame R (axisNormalScale R)) (hs : axisFrame S (axisNormalScale S))
    (h : (firstBlock S.toContinuousLinearMap).comp U = T.comp (firstBlock R.toContinuousLinearMap))
    (v : Axis2) : axisCoframe S (T v) = U (axisCoframe R v) := by
  have ht : firstBlock S.toContinuousLinearMap (U (axisCoframe R v)) =
      T (firstBlock R.toContinuousLinearMap (axisCoframe R v)) :=
    DFunLike.congr_fun h (axisCoframe R v)
  rw [(axis_inverse R _ hr v).1] at ht
  exact (congrArg (axisCoframe S) ht.symm).trans (axis_inverse S _ hs _).2

theorem tangent_on_overlap (h3 : 2 < n) (V : Σx → Axis2)
    (i j : (A).Chart) (a : (A).Arrow) (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    read_tangent x d n S anchor hn w V j ((ac) i j u) =
      (aq) i j a u (read_tangent x d n S anchor hn w V i u) := by
  have hv := (axis_change_read x d n S anchor hn w i j u hu).1
  have h₁ := (scale_frame x d n S anchor hn w h3 i u hu.1).1
  have h₂ := (scale_frame x d n S anchor hn w h3 j _ hv).1
  have h := (moved_blocks x d n S anchor hn w h3 i j a hi hj u hu ha).2.2.2.2.2.2.2.2.2
  let r := (RR) i (axisBase u)
  let s := (RR) j (axisBase ((ac) i j u))
  let y := (σ) i u
  let v := V y
  let z := (Dσ) i y v
  have hp := surface_point_change x d n S anchor hn w h3 i j u hu
  have hd := tangent_push x d n S anchor hn w h3 i j a hi hj u hu ha v
  have he := (congrArg (fun p : Σx => (Dσ) j p (V p)) hp).trans hd
  have hc := tangent_coframe_change r s ((aq) i j a u) (fderiv ℝ ((ac) i j) u) h₁ h₂ h z
  k036_done (congrArg (axisCoframe s) he).trans hc
#print axioms axis_order_at
#print axioms scale_frame
#print axioms read_tangent
#print axioms tangent_on_overlap
end Knot036.Chart
end
