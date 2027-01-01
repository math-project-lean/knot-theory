import NormalCover036
import FixedInverse036
import SubtypeRoots036
import TangentLocal036
import SurfacePoint036
import CoarseLinear036
import NormalAcross036
import NormalMatrix036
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

private theorem normal_frame_recover {M : Type*} [TopologicalSpace M]
    [ChartedSpace TE09.Plane M] [IsManifold (modelWithCornersSelf ℝ TE09.Plane) ∞ M]
    [T2Space M] [CompactSpace M]
    {E : M → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    (c : TE09.BundleChart E) (s : ∀ y, E y) (y : M) (hy : y ∈ c.base.source)
    (F : E y → Axis2) :
    F (s y) = F ((c.frame y).symm (c.coefficient s (c.base y))) := by
  have h := congrArg (c.frame y).symm (c.coefficient_at s hy)
  exact congrArg F (h.trans ((c.frame y).symm_apply_apply (s y))).symm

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
local notation "dX" => physical_dx x d n S anchor hn w

open TE09PhysicalNormal TE09NormalDensity GP041070 GP041071 GP041072 GP041073 GP031059
open Geometry.GP01
local notation "Fn" => physicalNormalFiber x d n S


local notation "Nm" => normal_matrix x d n S anchor hn w
local notation "Rν" => read_normal x d n S anchor hn w

def normal_value (y : Σx) : Plane := normalOrthogonalLift x d n S y ((Nsec).sectionValue y)
local notation "vN" => normal_value x d n S anchor hn w

theorem normal_coefficient (i : (A).Chart) (u : Axis2) (j : (Nat0).Index)
    (hy : (σ) i u ∈ ((Nat0).chart j).base.source) :
    let c := (Nat0).chart j
    let a : OpenPartialHomeomorph (Σx) Axis2 := c.base
    let gc : Axis2 → Axis2 := c.coefficient (Nsec).sectionValue
    (Rν) (vN) i u = (Nm) i j u (gc (a ((σ) i u))) := by
  let c := (Nat0).chart j
  let y := (σ) i u
  let F (q : (Fn) y) := (axisNormalScale ((RR) i (axisBase u)))⁻¹ •
    planeLast ((dX) i y.val (normalOrthogonalLift x d n S y q))
  k036_done normal_frame_recover c (Nsec).sectionValue y hy F
#print axioms normal_value
#print axioms normal_coefficient
end Knot036.Chart
end
