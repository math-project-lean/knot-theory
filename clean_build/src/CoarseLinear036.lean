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
import AreaChange036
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

def on_overlap (i j : (A).Chart) : Plane → Plane :=
  ((cm) j).symm ∘ ((cm) i)

local notation "ψ" => on_overlap x d n S anchor hn w

private theorem projection_near_axis {X : Type*} {J : Type*} (π₀ : J → Plane → X)
    (φ : Plane → Plane) (U : Set Plane) (z : Plane) {s t i j : J}
    (hs : s = i) (ht : t = j) (hU : U ∈ 𝓝 z)
    (h : ∀ v ∈ U, π₀ t (φ v) = π₀ s v) :
    ∀ᶠ v in 𝓝 z, π₀ j (φ v) = π₀ i v := by
  subst i j
  exact Filter.eventually_of_mem hU h

theorem coarse_linear (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    let D := fderiv ℝ ((A).arrow a) (axisBase u)
    let E := fderiv ℝ ((ψ) i j) (axisBase u)
    let P := fderiv ℝ ((ac) i j) u
    ContDiffAt ℝ ∞ ((ψ) i j) (axisBase u) ∧
      (∀ z, coverMap n (planeLast (D (axisNorm z))) = planeLast (E (axisNorm (coverMap n z)))) ∧
      (∀ z, E (axisBase z) = axisBase (P z)) := by
  have hv := (axis_change_read x d n S anchor hn w i j u hu).1
  have hd := (((A).arrow_smooth a).contDiffAt (((A).arrowDomain_open a).mem_nhds ha)).differentiableAt
    (by simp)
  have hp := (change_smooth x d n S anchor hn w h3 i j u hu).differentiableAt (by simp)
  have he := projection_near_axis (proj) ((A).arrow a) ((A).arrowDomain a) (axisBase u)
    hi hj (((A).arrowDomain_open a).mem_nhds ha) (fun v hv' => (A).arrow_projection a v hv')
  k036_done coarse_transition n hn ((proj) i) ((proj) j) ((cm) i) ((cm) j)
    ((A).arrow a) ((ac) i j) u (coarse_anchor x d n S anchor hn w i u hu.1)
    (coarse_anchor x d n S anchor hn w j ((ac) i j u) hv) hd hp he
    (lift_germ x d n S anchor hn w h3 i j a hi hj u hu ha)

def physical_dx (i : (A).Chart) (p : X₀) : Plane →L[ℝ] Plane :=
  mfderiv I₄ I₄ ((cm) i).symm p

local notation "dX" => physical_dx x d n S anchor hn w

theorem dx_bijective (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    Function.Bijective ((dX) i ((ap) i u)) := by
  k036_done coarse_deriv_bijective ((cm) i) ((ap) i u)
    (coarse_inverse x d n S anchor hn w i u hu).1

private theorem deriv_at_inverse {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold I₄ ∞ X] (e g : PartialDiffeomorph I₄ I₄ Plane X ∞)
    (p q : X) (z : Plane) (hp : p ∈ e.target) (hz : e.symm p = z)
    (hq : q ∈ g.target) (he : q = p) (v : TangentSpace I₄ p) :
    fderiv ℝ (g.symm ∘ e) z (mfderiv I₄ I₄ e.symm p v) =
      mfderiv I₄ I₄ g.symm p v := by
  subst q z
  exact coarse_deriv_transition e g p hp hq v

theorem dx_transition (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) (v : Plane) :
    fderiv ℝ ((ψ) i j) (axisBase u) ((dX) i ((ap) i u) v) =
      (dX) j ((ap) i u) v := by
  have hStepDomain := axis_change_read x d n S anchor hn w i j u hu
  have hv := hStepDomain.1
  have he := hStepDomain.2
  have hStepInverse := coarse_inverse x d n S anchor hn w i u hu.1
  have h₁ := hStepInverse.1
  have h₂ := hStepInverse.2
  have h₃ := (coarse_inverse x d n S anchor hn w j ((ac) i j u) hv).1
  k036_done deriv_at_inverse ((cm) i) ((cm) j) ((ap) i u) ((ap) j ((ac) i j u))
    (axisBase u) h₁ h₂ h₃ he v
#print axioms on_overlap
#print axioms coarse_linear
#print axioms physical_dx
#print axioms dx_bijective
#print axioms dx_transition
end Knot036.Chart
end
