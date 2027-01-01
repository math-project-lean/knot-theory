import K036ExplicitApplication
import SubtypeRoots036
import SurfacePoint036
import AreaCount036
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
local notation "GG" => P026LC.nativeLC (A) w.Q.D8.metric
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001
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

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

local notation "σ" => surface_point x d n S anchor hn w

private theorem widen_local_zero {X : Type*} (T : Set X) (K : Finset (↥T))
    (s : ↥T → ℝ) (y : ↥T) (z : X) (hy : y.val = z)
    {P B : Prop} {j : ℝ} (h : (P ↔ y ∈ K) ∧ (P → B ∧ j = s y)) :
    (P ↔ z ∈ widenZeros T K) ∧ (P → B ∧ j = widenSign T s z) := by
  subst z
  refine ⟨h.1.trans (widen_iff T K y).symm, fun hp => ?_⟩
  have hb := h.2 hp
  exact ⟨hb.1, hb.2.trans (widen_read T s y).symm⟩

theorem surface_zeros (h3 : 2 < n) (p q : Fin 4) (m : ℝ)
    (f : (A).Chart → Axis2 → Axis2) (K : Finset (Σx)) (sign : Σx → ℝ)
    (hlocal : ∀ i, ∀ u ∈ (au) i, ContDiffAt ℝ ∞ (f i) u ∧
      (f i u = 0 ↔ (σ) i u ∈ K) ∧
      (f i u = 0 → Function.Bijective (fderiv ℝ (f i) u) ∧ jacSign (f i) u = sign ((σ) i u)))
    (hg : ∀ i j, ∀ u ∈ (oa) i j,
      phaseCompatible
        (fun z => m * axialSlot ((channel) i) p q 0 z) (fun z => m * axialSlot ((channel) i) p q 1 z)
        (fun z => m * axialSlot ((channel) j) p q 0 z) (fun z => m * axialSlot ((channel) j) p q 1 z)
        (f i) (f j) ((ac) i j) u) :
    m * total_boundary x d n S anchor hn w p q = ∑ y ∈ K, sign y := by
  let T := GP031045Divisor.quotientPhysicalDivisor x d S.completion
  have hK (z : X₀) (hz : z ∈ widenZeros T K) : z ∈ (Σ₀) :=
    (congrArg (fun U : Set (X₀) => z ∈ U)
      (GP031045ReadbackV2.original_physical_divisor_eq_registered x d S.completion)).mp
      (widen_mem T K z hz)
  have hf (i : (A).Chart) : ContDiffOn ℝ ∞ (f i) ((au) i) :=
    fun u hu => (hlocal i u hu).1.contDiffWithinAt
  have hw (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) :=
    widen_local_zero T K sign ((σ) i u) ((ap) i u)
      (surface_point_val x d n S anchor hn w h3 i u hu) (hlocal i u hu).2
  have hz (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) := (hw i u hu).1
  have hs (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i) := (hw i u hu).2
  have count := k036_call (surface_root_count x d n S anchor hn w h3 p q m)
    [f, widenZeros T K, widenSign T sign, hK, hf, hz, hs, hg]
  exact count.trans (widen_sum T K sign)
#print axioms surface_zeros
end Knot036.Chart
end
