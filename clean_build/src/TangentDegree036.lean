import K036ExplicitApplication
import RestrictedAxis036
import SubtypeRoots036
import TangentLocal036
import SurfacePoint036
import ActualRows036
import PointwiseZeros036
import SurfaceGerms036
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


local notation "au" => axis_domain x d n S anchor hn w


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

local notation "Tsec" => TE09Applications.tangent x d n S hn w.Q.D7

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
local notation "Wσ" => surface_read x d n S anchor hn w

local notation "BA" => TE09ActualTangent.baseAtlas x d n S hn w.Q.D7
local notation "I₀" => 𝓘(ℝ,TE09.Plane)

def tangent_zeros : ℝ :=
  ∑ y ∈ (Tsec).zeros, sectionSign (Tsec) y

theorem tangent_count (h3 : 2 < n) :
    total_boundary x d n S anchor hn w 1 0 = tangent_zeros x d n S anchor hn w := by
  let V := vector_value (BA) (Tsec)
  let f := read_tangent x d n S anchor hn w V
  have hchg := tangent_on_overlap x d n S anchor hn w h3 V
  have hg := k036_call (tangent_germ x d n S anchor hn w h3) [f, hchg]
  have h₀ (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
      ContDiffAt ℝ ∞ (f i) u ∧ (f i u = 0 ↔ (σ) i u ∈ (Tsec).zeros) ∧
      (f i u = 0 → Function.Bijective (fderiv ℝ (f i) u) ∧
        jacSign (f i) u = sectionSign (Tsec) ((σ) i u)) := by
    have hscale := scale_frame x d n S anchor hn w h3 i u hu
    have hG := actual_frames x d n S anchor hn w i
    have hf := hG.frInv.contDiffAt (hG.domain.mem_nhds hu.1)
    have hW : ∀ᶠ v in 𝓝 u, ContMDiffAt I₀ I₂ ∞ ((Wσ) i) ((σ) i v) ∧
        Function.Bijective (mfderiv I₀ I₂ ((Wσ) i) ((σ) i v)) ∧ (Wσ) i ((σ) i v) = v := by
      filter_upwards [(axis_domain_open x d n S anchor hn w i).mem_nhds hu] with v hv
      have hr := surface_dx x d n S anchor hn w h3 i v hv
      exact ⟨hr.1,hr.2.1,(surface_source x d n S anchor hn w h3 i v hv).2⟩
    k036_done k036_call (tangent_local (BA) (Tsec))
      [(Wσ) i, (σ) i, u, (RR) i, axisNormalScale ((RR) i (axisBase u)),
       hf, hscale.1, hscale.2, surface_point_cont x d n S anchor hn w h3 i u hu, hW]
  have h := k036_call (surface_zeros x d n S anchor hn w h3 1 0 1)
    [f, (Tsec).zeros, sectionSign (Tsec), h₀, hg]
  exact (one_mul (total_boundary x d n S anchor hn w 1 0)).symm.trans h

theorem tangent_degree (h3 : 2 < n) :
    letI : Fintype ↥(Tsec).Z := (Tsec).finite_zeros.fintype
    tangent_total x d n S anchor hn w =
      ∑ z : ↥(Tsec).Z, ((SignType.sign ((Tsec).verticalDerivative z).det : ℤ) : ℝ) := by
  exact (total_boundary_rows x d n S anchor hn w h3).1.trans
    ((tangent_count x d n S anchor hn w h3).trans (actual_zero_sign (Tsec)))
#print axioms tangent_zeros
#print axioms tangent_count
#print axioms tangent_degree
end Knot036.Chart
end
