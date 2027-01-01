import CenterDerivative036
import SubtypeRoots036
import TestRegion036
import TangentLocal036
import SurfacePoint036
import CenterRay036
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
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w
local notation "oa" => axis_overlap x d n S anchor hn w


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

local notation "cm" => coarse_map x d n S anchor hn w

local instance : T2Space (Σx) := inferInstanceAs (T2Space ↥(GP031045Divisor.quotientPhysicalDivisor x d S.completion))
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local instance : ChartedSpace TE09.Plane (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance (s : Σx) : AddCommGroup (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (AddCommGroup (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))
local instance (s : Σx) : Module ℝ (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (Module ℝ (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))

local notation "σ" => surface_point x d n S anchor hn w
local notation "ψ" => on_overlap x d n S anchor hn w
local notation "dX" => physical_dx x d n S anchor hn w


open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingAttachment001 SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingMetricWindows001 SourceOpenCollarGluing
open SourceActualCapAttachment SourceOpenInclusionSmooth001 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809
local notation "oi" => GP031045V2.incomingInclusion x d S.completion
local notation "reg" => axis_region x d n S anchor hn w

open TE09NormalDensity Geometry.GP01
local notation "G₃" => GP03.actual x d n S hn w.Q.D7
local notation "O₄" => actualAmbientOrientation x d n S hn w.Q.D7 (G₃)

private theorem ray_image_target {U X : Type*} {f : U → X} {D : Set U}
    {p : X} (hp : p ∈ f '' D) (T : Set X) (h : ∀ v ∈ D, f v ∈ T) : p ∈ T := by
  obtain ⟨v, hv, rfl⟩ := hp
  exact h v hv

private theorem ray_overlap_test {U X : Type*} {f : U → X} {T : Set X}
    {V : Set U} {p : X} (hp : p ∈ f '' V) (hq : p ∈ T)
    (P : X → Prop) (h : ∀ v ∈ V, f v ∈ T → P (f v)) : P p := by
  obtain ⟨v, hv, rfl⟩ := hp
  exact h v hv hq

theorem oriented_coarse (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    let p := ((σ) i u).val
    frameTest ((O₄).topForm p) ((dX) i p) := by
  letI : PreconnectedSpace (Σx) := actual_sigma_connected x d n S
  let s : (A).Chart → Σx → Prop := fun j y =>
    frameTest ((O₄).topForm y.val) ((dX) j y.val)
  have hs (j : (A).Chart) (y : Σx) (hy : y ∈ (reg) j) :
      ∀ᶠ z in 𝓝 y, s j z ↔ s j y := by
    have hh := ray_image_target (f := (ap) j) (D := (au) j) (p := y.val)
      hy ((cm) j).target (fun v hv => (coarse_inverse x d n S anchor hn w j v hv).1)
    exact (continuous_subtype_val.continuousAt (x := y)).eventually
      (frame_test_local (O₄) ((cm) j) y.val hh)
  have hc (j k : (A).Chart) (y : Σx) (hj : y ∈ (reg) j) (hk : y ∈ (reg) k) : s j y ↔ s k y := by
    refine ray_overlap_test (f := (ap) j) (V := (au) j) (p := y.val)
      (T := (ap) k '' (au) k) hj hk
      (fun p => frameTest ((O₄).topForm p) ((dX) j p) ↔
        frameTest ((O₄).topForm p) ((dX) k p)) ?_
    intro v hv hm
    have ht : v ∈ (oa) j k := ⟨hv,hm⟩
    let P := fderiv ℝ ((ψ) j k) (axisBase v)
    have hq : (dX) k ((ap) j v) = P.comp ((dX) j ((ap) j v)) :=
      ContinuousLinearMap.ext (fun t => (dx_transition x d n S anchor hn w j k v ht t).symm)
    exact frame_test_transfer _ _ _ P hq (chart_parity x d n S anchor hn w h3 j k v ht)
  have hcenter := center_belongs x d n S anchor hn w h3
  let j := hcenter.choose
  have hcap := hcenter.choose_spec
  let q := hcap.choose
  have hw := hcap.choose_spec
  let a : Σx := ⟨(oi) incoming_center,center_divisor x d n S⟩
  have h₀ : s j a := by
    exact (frame_test_iff ((O₄).topForm a.val) ((dX) j a.val) _
      (incoming_diff_bijective x d n S)).mpr
        (mul_pos (center_ray x d n S anchor hn w) (incoming_center_det x d n hn S q hw.2.1 ((cm) j) hw.2.2))
  have hcov := axis_region_cover x d n S anchor hn w h3
  have hop := axis_region_open x d n S anchor hn w h3
  exact propagate_sign (reg) s hop hcov hs hc a j hw.1 h₀ i ((σ) i u)
    ⟨u,hu,(surface_point_val x d n S anchor hn w h3 i u hu).symm⟩
#print axioms oriented_coarse
end Knot036.Chart
end
