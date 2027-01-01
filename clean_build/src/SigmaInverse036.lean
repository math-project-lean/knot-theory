import RestrictedAxis036
import BlockSign036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import FiniteCoordinates036
import PhasePower036
import CoarseGerm036
import SiteAnchor036
import SubtypeRoots036
import NaturalFrame036
import ChartRepresentation036
import ConeSlope036
import AreaDomain036
import TangentLocal036
import SurfacePoint036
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


open private tag_chart_smooth from SectionCoordinates036

theorem sigma_inverse (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i)
    (k : TE09.SmoothBaseChart (Σx)) (hy : (σ) i u ∈ k.val.source) :
    let a : OpenPartialHomeomorph (Σx) Axis2 := k.val
    let P := a ∘ (σ) i
    let W := (Wσ) i ∘ a.symm
    ContMDiffAt I₂ I₂ ∞ ((σ) i) u ∧ ContDiffAt ℝ ∞ P u ∧
      Function.Bijective (fderiv ℝ P u) ∧
      (fderiv ℝ W (P u)).comp (fderiv ℝ P u) = ContinuousLinearMap.id ℝ Axis2 := by
  let a : OpenPartialHomeomorph (Σx) Axis2 := k.val
  let P : Axis2 → Axis2 := a ∘ (σ) i
  let W : Axis2 → Axis2 := (Wσ) i ∘ a.symm
  have hPoint : ContinuousAt ((σ) i) u :=
    surface_point_cont x d n S anchor hn w h3 i u hu
  have hP : ContinuousAt P u := (a.continuousAt hy).comp hPoint
  have hDx := surface_dx x d n S anchor hn w h3 i u hu
  have hW := tag_inverse k ((Wσ) i) ((σ) i u) hy hDx.1 hDx.2.1
  have hSource : ∀ᶠ z in 𝓝 u, (σ) i z ∈ a.source :=
    hPoint.eventually (a.open_source.eventually_mem hy)
  have hAxial : ∀ᶠ z in 𝓝 u, z ∈ (au) i :=
    (axis_domain_open x d n S anchor hn w i).eventually_mem hu
  have hRead : ∀ᶠ z in 𝓝 u, W (P z) = z := by
    filter_upwards [hSource, hAxial] with z hz hzA
    change (Wσ) i (a.symm (a ((σ) i z))) = z
    rw [a.left_inv hz]
    exact (surface_source x d n S anchor hn w h3 i z hzA).2
  obtain ⟨hPSmooth, hPBij, hDeriv⟩ := inverse_read P W u hP hW.1 hW.2 hRead
  have hInvChart : ContMDiffAt I₂ I₂ ∞ (a.symm : Axis2 → Σx) (P u) :=
    tag_chart_smooth k ((σ) i u) hy
  have hGerm : (σ) i =ᶠ[𝓝 u] ((a.symm : Axis2 → Σx) ∘ P) := by
    filter_upwards [hSource] with z hz
    exact (a.left_inv hz).symm
  have hSmooth : ContMDiffAt I₂ I₂ ∞ ((σ) i) u :=
    (hInvChart.comp u hPSmooth.contMDiffAt).congr_of_eventuallyEq hGerm
  exact ⟨hSmooth, hPSmooth, hPBij, hDeriv⟩

#print axioms sigma_inverse

end Knot036.Chart
end
