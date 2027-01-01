import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE09
import BlockSign036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import FiniteCoordinates036
import PhasePower036
import SiteAnchor036
import NaturalFrame036
import ChartRepresentation036
import ConeSlope036
import AreaDomain036
import SimplifyOrbital036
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
local notation "proj" => (A).projection
local notation "ix" => w.Q.D7.charts.finite.index


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w


open Manifold
open scoped Manifold
open GP031050
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Σx" => OriginalSigma x d S.completion
local notation "lift0" => PartialDiffeomorph I₄ I₄ Plane (X₀) ∞
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S
local instance : ChartedSpace Axis2 (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold I₂ ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance : CompactSpace (Σx) := (GP031067.actual_closed_surface_law x d n S).1

theorem native_reduced (i : (A).Chart) :
    ∃ e : lift0, ∀ u ∈ (au) i, anchored n ((proj) i) u e := by
  obtain ⟨e,he⟩ := site_anchor x d n hn S w.Q.D7.charts.beta ((ix) i)
  refine ⟨e,fun u hu => ?_⟩
  k036_done k036_call (he u) [hu.1, hu.2]

def coarse_map (i : (A).Chart) : lift0 :=
  Classical.choose (native_reduced x d n S anchor hn w i)
local notation "cm" => coarse_map x d n S anchor hn w

theorem coarse_anchor (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    anchored n ((proj) i) u ((cm) i) :=
  Classical.choose_spec (native_reduced x d n S anchor hn w i) u hu

theorem coarse_axis (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    (cm) i (axisBase u) = (ap) i u := (anchor_value (coarse_anchor x d n S anchor hn w i u hu)).symm

private theorem inverse_at_image {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (z : Plane) (p : X)
    (hz : z ∈ e.source) (he : e z = p) :
    p ∈ e.target ∧ e.symm p = z := by
  subst p
  exact ⟨e.toPartialEquiv.map_source hz, e.toPartialEquiv.left_inv hz⟩

theorem coarse_inverse (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    (ap) i u ∈ ((cm) i).target ∧ ((cm) i).symm ((ap) i u) = axisBase u := by
  have hv := (coarse_anchor x d n S anchor hn w i u hu).1
  exact inverse_at_image ((cm) i) (axisBase u) ((ap) i u) hv
    (coarse_axis x d n S anchor hn w i u hu)

theorem coarse_covers (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    (ap) i u ∈ GP031045Divisor.quotientPhysicalDivisor x d S.completion := by
  have he := GP031045ReadbackV2.original_physical_divisor_eq_registered x d S.completion
  refine (Set.ext_iff.mp he ((ap) i u)).mpr ?_
  k036_done (native_is_fixed x d n S anchor hn w h3 i (axisBase u) hu.1).mpr
    ⟨congrArg axisBase (planeFirst_left u),hu.2⟩
#print axioms native_reduced
#print axioms coarse_map
#print axioms coarse_anchor
#print axioms coarse_axis
#print axioms coarse_inverse
#print axioms coarse_covers
end Knot036.Chart
end
