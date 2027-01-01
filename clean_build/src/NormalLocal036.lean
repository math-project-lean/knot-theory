import SplittingColumns036
import NormalCover036
import CenterDerivative036
import SubtypeRoots036
import TestRegion036
import TangentLocal036
import SurfacePoint036
import AdaptedColumns036
import GlobalRay036
import NormalCoefficient036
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

private theorem normal_local_transfer (f G P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (u : Axis2) (Z : Prop) (sign : ℝ)
    (hc : ContDiffAt ℝ ∞ G (P u) ∧ (G (P u) = 0 ↔ Z) ∧
      (G (P u) = 0 → Function.Bijective (fderiv ℝ G (P u)) ∧ jacSign G (P u) = sign))
    (hP : ContDiffAt ℝ ∞ P u) (hQ : ContDiffAt ℝ ∞ Q u)
    (he : ∀ᶠ z in 𝓝 u, f z = Q z (G (P z)))
    (hp : Function.Bijective (fderiv ℝ P u))
    (hq : Function.Bijective (Q u) ∧ 0 < (Q u).det * (fderiv ℝ P u).det) :
    ContDiffAt ℝ ∞ f u ∧ (f u = 0 ↔ Z) ∧
      (f u = 0 → Function.Bijective (fderiv ℝ f u) ∧ jacSign f u = sign) := by
  obtain ⟨h₁,h₂,h₃⟩ := positive_zero_change f G P Q u hc.1 hP hQ he hq.1 hp hq.2
    (fun h => (hc.2.2 h).1)
  exact ⟨h₁,h₂.trans hc.2.1,fun h => ⟨(h₃ h).1,(h₃ h).2.trans (hc.2.2 (h₂.mp h)).2⟩⟩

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

local notation "Nsec" => TE09Applications.normal x d n S hn w.Q.D7
local notation "Nat0" => TE09ActualNormal.normalAtlas x d n S hn w.Q.D7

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
local notation "dX" => physical_dx x d n S anchor hn w
local notation "Dσ" => surface_deriv x d n S anchor hn w

open TE09PhysicalNormal TE09NormalDensity GP041070 GP041071 GP041072 GP041073 GP031059
open Geometry.GP01


local notation "Nm" => normal_matrix x d n S anchor hn w
local notation "Rν" => read_normal x d n S anchor hn w

local notation "vN" => normal_value x d n S anchor hn w

theorem normal_local (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :
    let f := (Rν) (vN) i
    ContDiffAt ℝ ∞ f u ∧ (f u = 0 ↔ (σ) i u ∈ (Nsec).zeros) ∧
      (f u = 0 → Function.Bijective (fderiv ℝ f u) ∧ jacSign f u = sectionSign (Nsec) ((σ) i u)) := by
  let y := (σ) i u
  have hj0 := Set.mem_iUnion.mp ((Nat0).cover (Set.mem_univ y))
  let j := hj0.choose
  have hj := hj0.choose_spec
  let c := (Nat0).chart j
  let k : TE09.SmoothBaseChart (Σx) := ⟨c.base,c.base_smooth⟩
  let a : OpenPartialHomeomorph (Σx) Axis2 := c.base
  let G : Axis2 → Axis2 := c.coefficient (Nsec).sectionValue
  let f := (Rν) (vN) i
  let P : Axis2 → Axis2 := a ∘ (σ) i
  let W : Axis2 → Axis2 := (Wσ) i ∘ a.symm
  let D := (dX) i y.val
  let t := axisNormalScale ((RR) i (axisBase u))
  let U := fderiv ℝ W (P u)
  let B : Axis2 →L[ℝ] Axis2 := planeLast.comp (D.comp
    ((normalOrthogonalLift x d n S y).comp (c.frame y).symm.toLinearMap).toContinuousLinearMap)
  have hj' : y ∈ c.base.source := hj
  have hs := sigma_inverse x d n S anchor hn w h3 i u hu k hj'
  have hY := hs.1
  have hP := hs.2.1
  have hp := hs.2.2.1
  have hw := hs.2.2.2
  have ht0 := oriented_columns x d n S anchor hn w j y hj'
  let L := ht0.choose
  have hT := ht0.choose_spec.1
  have hN := ht0.choose_spec.2.1
  have hL := ht0.choose_spec.2.2
  have hm : 0 < (D.comp L).det :=
    frame_test_positive _ D L (oriented_coarse x d n S anchor hn w h3 i u hu) hL
  have hd := surface_dx x d n S anchor hn w h3 i u hu
  have hT' (v) : D.comp L (axisBase v) = axisBase (U v) := by
    have hv : U v = (Dσ) i y (tag_back k y v) := tag_derivative k ((Wσ) i) y hj' hd.1 v
    exact (congrArg D (hT v)).trans
      ((hd.2.2 (tag_back k y v)).trans (congrArg axisBase hv.symm))
  have hN' (v) : planeLast (D.comp L (axisNorm v)) = B v := by
    exact congrArg (fun q : Plane => planeLast (D q)) (hN v)
  have ht : 0 < t := (scale_frame x d n S anchor hn w h3 i u hu).1.1
  have hq : Function.Bijective ((Nm) i j u) ∧ 0 < ((Nm) i j u).det * (fderiv ℝ P u).det :=
    normal_slot_pos U B (fderiv ℝ P u) (D.comp L) hT' hN' hw hm t⁻¹ (inv_pos.mpr ht)
  have hc := tag_read (Nsec) y j hj'
  have he : ∀ᶠ z in 𝓝 u, f z = (Nm) i j z (G (P z)) := by
    exact (hY.continuousAt.eventually (a.open_source.eventually_mem hj')).mono
      (fun z hz => normal_coefficient x d n S anchor hn w i z j hz)
  have hQ := normal_matrix_smooth x d n S anchor hn w h3 i u hu j hj'
  k036_done normal_local_transfer f G P ((Nm) i j) u (y ∈ (Nsec).zeros)
    (sectionSign (Nsec) y) hc hP hQ he hp hq
#print axioms normal_local
end Knot036.Chart
end
