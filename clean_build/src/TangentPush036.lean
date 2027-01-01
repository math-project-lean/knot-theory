import RestrictedAxis036
import BlockSign036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import FiniteCoordinates036
import PhasePower036
import CoarseGerm036
import SiteAnchor036
import ZeroTags036
import NaturalFrame036
import ChartRepresentation036
import ConeSlope036
import AreaDomain036
import SimplifyOrbital036
import ActualCoarse036
import CoarseLinear036
import SurfacePoint036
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
local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w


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
local notation "iΣ" => (Subtype.val : (Σx) → (X₀))
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

local notation "σ" => surface_point x d n S anchor hn w
local notation "Wσ" => surface_read x d n S anchor hn w
local notation "ψ" => on_overlap x d n S anchor hn w
local notation "dX" => physical_dx x d n S anchor hn w
local notation "Dσ" => surface_deriv x d n S anchor hn w

def surface_lift (p : Σx) : Axis2 →L[ℝ] Plane := mfderiv I₂ I₄ (iΣ) p

theorem surface_dx (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    let y := (σ) i u
    ContMDiffAt I₂ I₂ ∞ ((Wσ) i) y ∧ Function.Bijective ((Dσ) i y) ∧
    ∀ v, (dX) i y.val (surface_lift x d n S y v) = axisBase ((Dσ) i y v) := by
  have hS₀ := GP031067.actual_closed_surface_law x d n S
  have hf : ContMDiff I₂ I₄ ∞ (iΣ) := hS₀.2.2.1
  have hi : ∀ y : Σx, Function.Injective (mfderiv I₂ I₄ (iΣ) y) := hS₀.2.2.2.2.1
  exact restricted_axis (iΣ) ((cm) i) ((σ) i u) (hf _) (hi _)
    (surface_source x d n S anchor hn w h3 i u hu).1
    (surface_axial x d n S anchor hn w h3 i u hu)

theorem tangent_push (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) (v : Axis2) :
    (Dσ) j ((σ) i u) v = fderiv ℝ ((ac) i j) u ((Dσ) i ((σ) i u) v) := by
  let y := (σ) i u
  have hv := (axis_change_read x d n S anchor hn w i j u hu).1
  have h₁ := (surface_dx x d n S anchor hn w h3 i u hu.1).2.2 v
  have h₂ := (surface_dx x d n S anchor hn w h3 j _ hv).2.2 v
  rw [surface_point_change x d n S anchor hn w h3 i j u hu] at h₂
  have ht := dx_transition x d n S anchor hn w i j u hu (surface_lift x d n S y v)
  rw [← surface_point_val x d n S anchor hn w h3 i u hu.1] at ht
  change fderiv ℝ ((ψ) i j) (axisBase u) ((dX) i y.val (surface_lift x d n S y v)) =
    (dX) j y.val (surface_lift x d n S y v) at ht
  have hx := (coarse_linear x d n S anchor hn w h3 i j a hi hj u hu ha).2.2 ((Dσ) i y v)
  have he := h₂.symm.trans (ht.symm.trans
    ((congrArg (fderiv ℝ ((ψ) i j) (axisBase u)) h₁).trans hx))
  exact (planeFirst_left _).symm.trans ((congrArg planeFirst he).trans (planeFirst_left _))
#print axioms surface_lift
#print axioms surface_dx
#print axioms tangent_push
end Knot036.Chart
end
