import NormalCover036
import FixedInverse036
import SubtypeRoots036
import TangentLocal036
import SurfacePoint036
import CoarseLinear036
import NormalLiftRead036
import SigmaInverse036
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

local notation "cm" => coarse_map x d n S anchor hn w
local notation "iΣ" => (Subtype.val : (Σx) → (X₀))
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


def normal_matrix (i : (A).Chart) (j : (Nat0).Index) (u : Axis2) : Axis2 →L[ℝ] Axis2 :=
  let y := (σ) i u
  let L := (normalOrthogonalLift x d n S y).comp (((Nat0).chart j).frame y).symm.toLinearMap
  (axisNormalScale ((RR) i (axisBase u)))⁻¹ •
    planeLast.comp (((dX) i y.val).comp L.toContinuousLinearMap)
local notation "Nm" => normal_matrix x d n S anchor hn w

theorem normal_matrix_smooth (h3 : 2 < n) (i : (A).Chart) (u : Axis2) (hu : u ∈ (au) i)
    (j : (Nat0).Index) (hy : (σ) i u ∈ ((Nat0).chart j).base.source) :
    ContDiffAt ℝ ∞ ((Nm) i j) u := by
  let c := (Nat0).chart j
  let k : TE09.SmoothBaseChart (Σx) := ⟨c.base,c.base_smooth⟩
  let y := (σ) i u
  let t (v : Axis2) := axisNormalScale ((RR) i (axisBase v))
  let e := (cm) i
  have ha : 0 < t u := (scale_frame x d n S anchor hn w h3 i u hu).1.1
  have hG := actual_frames x d n S anchor hn w i
  have ht : ContDiffAt ℝ ∞ t u := normal_scale_smooth ((RR) i) u
    (hG.fr.contDiffAt (hG.domain.mem_nhds hu.1))
  obtain ⟨z,Q,hQ⟩ := normal_coordinates x d n S anchor hn w j
  let F (q : X₀) := ((dX) i q).comp (chartDifferential (F := Plane) z.val q).inverse
  let M (v : Axis2) := (t v)⁻¹ • planeLast.comp ((F ((σ) i v).val).comp Q)
  have he := (surface_source x d n S anchor hn w h3 i u hu).1
  have hF : ContMDiffAt I₄ 𝓘(ℝ,TangentMat) ∞ F y.val :=
    fixed_change_smooth e z.val y.val (hQ _ hy).1 he
  have hY := (sigma_inverse x d n S anchor hn w h3 i u hu k hy).1
  have hL : ContMDiff I₂ I₄ ∞ (iΣ) := (GP031067.actual_closed_surface_law x d n S).2.2.1
  have hJ : ContMDiffAt I₂ I₄ ∞ ((iΣ) ∘ (σ) i) u := (hL ((σ) i u)).comp u hY
  have hJ' : ContMDiffAt I₂ 𝓘(ℝ,TangentMat) ∞ (F ∘ ((iΣ) ∘ (σ) i)) u := hF.comp u hJ
  have hD : ContDiffAt ℝ ∞ (fun v => F ((σ) i v).val) u :=
    hJ'.contDiffAt
  have hM : ContDiffAt ℝ ∞ M u := (ht.inv ha.ne').smul
    (contDiffAt_const.clm_comp (hD.clm_comp contDiffAt_const))
  apply hM.congr_of_eventuallyEq
  filter_upwards [hY.continuousAt.eventually (c.base.open_source.eventually_mem hy),
    (axis_domain_open x d n S anchor hn w i).eventually_mem hu] with v hv hv'
  apply ContinuousLinearMap.ext
  intro a
  change (t v)⁻¹ • planeLast ((dX) i ((σ) i v).val
    (normalOrthogonalLift x d n S ((σ) i v) ((((Nat0).chart j).frame ((σ) i v)).symm a))) =
      (t v)⁻¹ • planeLast (F ((σ) i v).val (Q a))
  rw [(hQ _ hv).2 a]
  exact congrArg (fun v' : Axis2 => (t v)⁻¹ • v')
    (normal_lift_read x d n S anchor hn w h3 i v hv' _)
#print axioms normal_matrix
#print axioms normal_matrix_smooth
end Knot036.Chart
end
