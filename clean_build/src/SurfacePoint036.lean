import CoarseDeriv036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE09
import BlockSign036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import FiniteCoordinates036
import PhasePower036
import CoarseGerm036
import SiteAnchor036
import NaturalFrame036
import ChartRepresentation036
import ConeSlope036
import AreaDomain036
import SimplifyOrbital036
import ActualCoarse036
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
local notation "Σ₀" => actualTwoCapDivisor x d S.completion


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w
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
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def surface_point (i : (A).Chart) (u : Axis2) : Σx := by
  classical
  exact if h : (ap) i u ∈ GP031045Divisor.quotientPhysicalDivisor x d S.completion
    then ⟨(ap) i u,h⟩
    else GP031048.incomingDiskInDivisor x d S.completion
      ⟨(0 : Axis2),show (0 : Axis2) ∈ Metric.ball 0 1 from by simp⟩

def surface_read (i : (A).Chart) (p : Σx) : Axis2 :=
  planeFirst (((cm) i).symm p.val)

def surface_deriv (i : (A).Chart) (p : Σx) : Axis2 →L[ℝ] Axis2 :=
  mfderiv I₂ I₂ (surface_read x d n S anchor hn w i) p

local notation "σ" => surface_point x d n S anchor hn w
local notation "Wσ" => surface_read x d n S anchor hn w

theorem surface_point_val (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    ((σ) i u).val = (ap) i u := by
  rw [surface_point,dif_pos (coarse_covers x d n S anchor hn w h3 i u hu)]

theorem surface_point_change (h3 : 2 < n) (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    (σ) j ((ac) i j u) = (σ) i u := by
  obtain ⟨hv,he⟩ := axis_change_read x d n S anchor hn w i j u hu
  apply Subtype.ext
  rw [surface_point_val x d n S anchor hn w h3 j _ hv,surface_point_val x d n S anchor hn w h3 i _ hu.1]
  exact he

theorem surface_point_cont (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    ContinuousAt ((σ) i) u := by
  have hc : ContinuousAt ((ap) i) u := ((A).projection_continuous i |>.continuousAt
    (((A).domain_open i).mem_nhds hu.1)).comp axisBase_continuous.continuousAt
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact hc.congr_of_eventuallyEq (((axis_domain_open x d n S anchor hn w i).eventually_mem hu).mono
    (fun v hv => surface_point_val x d n S anchor hn w h3 i v hv))

theorem surface_source (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    ((σ) i u).val ∈ ((cm) i).target ∧ (Wσ) i ((σ) i u) = u := by
  have h := coarse_inverse x d n S anchor hn w i u hu
  rw [surface_read,surface_point_val x d n S anchor hn w h3 i _ hu,h.2,planeFirst_left]
  exact ⟨h.1,rfl⟩

theorem surface_axial (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    ∀ᶠ y : Σx in 𝓝 ((σ) i u), planeLast (((cm) i).symm y.val) = 0 := by
  have hO := (A).projection_open i _ ((A).domain_open i) (Set.Subset.refl _)
  have hm : ((σ) i u).val ∈ (proj) i '' (A).domain i :=
    ⟨_,hu.1,(surface_point_val x d n S anchor hn w h3 i _ hu).symm⟩
  filter_upwards [continuous_subtype_val.continuousAt (hO.mem_nhds hm)] with y hy
  have hv : y.val ∈ (ap) i '' (au) i := by
    have hz : y.val ∈ (Σ₀) := (congrArg (fun T : Set (X₀) => y.val ∈ T)
      (GP031045ReadbackV2.original_physical_divisor_eq_registered x d S.completion)).mp y.property
    exact (congrArg (fun T : Set (X₀) => y.val ∈ T)
      (native_axis_image x d n S anchor hn w h3 i)).mpr ⟨hz,hy⟩
  obtain ⟨v,hv,he⟩ := hv
  exact (congrArg (fun z => planeLast (((cm) i).symm z)) he.symm).trans
    ((congrArg planeLast (coarse_inverse x d n S anchor hn w i v hv).2).trans (planeLast_base v))
#print axioms surface_point
#print axioms surface_read
#print axioms surface_deriv
#print axioms surface_point_val
#print axioms surface_point_change
#print axioms surface_point_cont
#print axioms surface_source
#print axioms surface_axial
end Knot036.Chart
end
