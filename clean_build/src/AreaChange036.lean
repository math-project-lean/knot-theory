import K036ExplicitApplication
import SectorFinitePart
import NativeSites036
import SymbolTransport036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import FamilyTurns036
import SheetFrame036
import SplitAction036
import SourceHue036
import CartanAngles036
import PlaneClass036
import OrientationScalar036
import SelectedSign036
import K036CylinderIncoming
import K036CylinderOutgoing
import IncomingEndGap
import OutgoingEndGap
import DeckIdentity
import KadBalance
import ClosedFormula
import PhysicalNatural036
import PatchDensity
import SourceParallel036
import SheetOrbit036
import RowsIntegrable036
import FoldSheet036
import TwoCurlRows036
import AreaDomain036

set_option linter.unusedSectionVars false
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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix


open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001
local notation "proj" => (A).projection

local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

private theorem uniqueAxisLift (I : Type*) (Y : Type*) (p : I → Plane → Y) (T : Set Y)
    (D : I → Set Plane) (m : I → ℕ) (s t i j : I) (hi : s = i) (hj : t = j)
    (u v : Axis2) (z : Plane)
    (fixedP : ∀ b ∈ D i, p i b ∈ T ↔ axisBase (planeFirst b) = b ∧ m i ≠ 1)
    (fixedQ : ∀ b ∈ D j, p j b ∈ T ↔ axisBase (planeFirst b) = b ∧ m j ≠ 1)
    (inj : Set.InjOn (fun b => p j (axisBase b)) {b : Axis2 | axisBase b ∈ D j ∧ m j ≠ 1})
    (hu : axisBase u ∈ D i ∧ m i ≠ 1) (hv : axisBase v ∈ D j ∧ m j ≠ 1)
    (hz : z ∈ D t) (he : p t z = p s (axisBase u)) (hv' : p j (axisBase v) = p i (axisBase u)) :
    z = axisBase v := by
  have hmem : z ∈ D j := (congrArg (fun k => z ∈ D k) hj).mp hz
  have hproj : p j z = p i (axisBase u) :=
    (congrArg (fun k => p k z) hj).symm.trans
      (he.trans (congrArg (fun k => p k (axisBase u)) hi))
  have hp := (fixedP _ hu.1).mpr ⟨congrArg axisBase (planeFirst_left u),hu.2⟩
  have hq : p j z ∈ T := (congrArg (fun b => b ∈ T) hproj).mpr hp
  have hfix := (fixedQ z hmem).mp hq
  have ha := hfix.1
  have ht : planeFirst z = v :=
    @inj (planeFirst z) ⟨(congrArg (fun b => b ∈ D j) ha).mpr hmem,hfix.2⟩ v hv
      ((congrArg (p j) ha).trans (hproj.trans hv'.symm))
  exact ha.symm.trans (congrArg axisBase ht)

private theorem germFromAxisLift (φ : Plane → Plane) (f : Axis2 → Axis2) (u : Axis2)
    (U : Set Axis2) (D : Set Plane) (hU : IsOpen U) (hD : IsOpen D)
    (hu : u ∈ U) (ha : axisBase u ∈ D)
    (hread : ∀ v ∈ U, axisBase v ∈ D → φ (axisBase v) = axisBase (f v)) :
    (φ ∘ inclAxis) =ᶠ[𝓝 u] (inclAxis ∘ f) := by
  have h₁ : ∀ᶠ v in 𝓝 u, v ∈ U := hU.mem_nhds hu
  have h₂ : ∀ᶠ v in 𝓝 u, axisBase v ∈ D :=
    axisBase_continuous.continuousAt (hD.mem_nhds ha)
  exact (h₁.and h₂).mono fun v hv => hread v hv.1 hv.2

private theorem smoothAxisGerm (φ : Plane → Plane) (f : Axis2 → Axis2) (u : Axis2)
    (D : Set Plane) (hφ : ContDiffOn ℝ ∞ φ D) (hD : IsOpen D) (hu : axisBase u ∈ D)
    (he : (φ ∘ inclAxis) =ᶠ[𝓝 u] (inclAxis ∘ f)) :
    ContDiffAt ℝ ∞ f u := by
  have hφu : ContDiffAt ℝ ∞ φ (inclAxis u) := hφ.contDiffAt (hD.mem_nhds hu)
  have hs : ContDiffAt ℝ ∞ (φ ∘ inclAxis) u :=
    hφu.comp u inclAxis.contDiff.contDiffAt
  refine (planeFirst.contDiff.contDiffAt.comp u hs).congr_of_eventuallyEq ?_
  exact Filter.Eventually.mono he fun z hz =>
    (planeFirst_left (f z)).symm.trans (congrArg planeFirst hz.symm)

private theorem smoothFromAxisLift (I : Type*) (J : Type*) (src tgt : J → I)
    (φ : J → Plane → Plane) (D : J → Set Plane) (i j : I)
    (f : Axis2 → Axis2) (U : Set Axis2) (u : Axis2) (hu : u ∈ U)
    (hs : ∀ a, ContDiffOn ℝ ∞ (φ a) (D a)) (ho : ∀ a, IsOpen (D a))
    (hl : ∃ a, src a = i ∧ tgt a = j ∧ axisBase u ∈ D a ∧
      φ a (axisBase u) = axisBase (f u))
    (hg : ∀ a, src a = i → tgt a = j → ∀ v ∈ U, axisBase v ∈ D a →
      (φ a ∘ inclAxis) =ᶠ[𝓝 v] (inclAxis ∘ f)) :
    ContDiffAt ℝ ∞ f u :=
  hl.elim fun a h =>
    smoothAxisGerm (φ a) f u (D a) (hs a) (ho a) h.2.2.1
      (hg a h.1 h.2.1 u hu h.2.2.1)

private theorem derivAxisGerm (φ : Plane → Plane) (f : Axis2 → Axis2) (u v : Axis2)
    (D : Set Plane) (hφ : ContDiffOn ℝ ∞ φ D) (hD : IsOpen D) (hu : axisBase u ∈ D)
    (hf : ContDiffAt ℝ ∞ f u) (he : (φ ∘ inclAxis) =ᶠ[𝓝 u] (inclAxis ∘ f)) :
    fderiv ℝ φ (axisBase u) (axisBase v) = axisBase (fderiv ℝ f u v) := by
  have hφu : DifferentiableAt ℝ φ (inclAxis u) :=
    (hφ.contDiffAt (hD.mem_nhds hu)).differentiableAt (by simp)
  have hc := hf.differentiableAt (by simp)
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u hφu inclAxis.differentiableAt, fderiv_comp u inclAxis.differentiableAt hc,
    inclAxis.fderiv, inclAxis.fderiv] at hh
  exact DFunLike.congr_fun hh v

theorem change_lift (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    ∃ a : (A).Arrow, (A).sourceChart a = i ∧ (A).targetChart a = j ∧
      axisBase u ∈ (A).arrowDomain a ∧ (A).arrow a (axisBase u) = axisBase ((ac) i j u) := by
  have hread := axis_change_read x d n S anchor hn w i j u hu
  k036_bind w.Q.D7.laws.lift_complete from_slots
    [i, j, axisBase u, axisBase ((ac) i j u), hu.1.1, hread.1.1, hread.2.symm]

theorem axis_lift_read (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    (A).arrow a (axisBase u) = axisBase ((ac) i j u) := by
  have hread := axis_change_read x d n S anchor hn w i j u hu
  have hm := k036_call ((A).arrow_mem a) [axisBase u, ha]
  have hp := k036_call ((A).arrow_projection a) [axisBase u, ha]
  k036_bind uniqueAxisLift (A).Chart (ActualTwoCapAttachment x d S.completion) from_slots
    [(proj), actualTwoCapDivisor x d S.completion, (A).domain, (A).order,
     (A).sourceChart a, (A).targetChart a, i, j, hi, hj,
     u, (ac) i j u, (A).arrow a (axisBase u),
     native_is_fixed x d n S anchor hn w h3 i,
     native_is_fixed x d n S anchor hn w h3 j,
     axis_project_inj x d n S anchor hn w j, hu.1, hread.1, hm, hp, hread.2]

theorem lift_germ (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) :
    ((A).arrow a ∘ inclAxis) =ᶠ[𝓝 u] (inclAxis ∘ (ac) i j) := by
  k036_bind germFromAxisLift from_slots
    [(A).arrow a, (ac) i j, u, (oa) i j, (A).arrowDomain a,
     overlap_open x d n S anchor hn w h3 i j, (A).arrowDomain_open a, hu, ha,
     axis_lift_read x d n S anchor hn w h3 i j a hi hj]

theorem change_smooth (h3 : 2 < n) (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    ContDiffAt ℝ ∞ ((ac) i j) u := by
  k036_bind smoothFromAxisLift (A).Chart (A).Arrow from_slots
    [(A).sourceChart, (A).targetChart, (A).arrow, (A).arrowDomain, i, j,
     (ac) i j, (oa) i j, u, hu, (A).arrow_smooth, (A).arrowDomain_open,
     change_lift x d n S anchor hn w i j u hu, lift_germ x d n S anchor hn w h3 i j]

theorem change_deriv (h3 : 2 < n) (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (u : Axis2) (hu : u ∈ (oa) i j) (ha : axisBase u ∈ (A).arrowDomain a) (v : Axis2) :
    fderiv ℝ ((A).arrow a) (axisBase u) (axisBase v) =
      axisBase (fderiv ℝ ((ac) i j) u v) := by
  k036_bind derivAxisGerm from_slots
    [(A).arrow a, (ac) i j, u, v, (A).arrowDomain a, (A).arrow_smooth a,
     (A).arrowDomain_open a, ha, change_smooth x d n S anchor hn w h3 i j u hu,
     lift_germ x d n S anchor hn w h3 i j a hi hj u hu ha]

#print axioms change_lift
#print axioms axis_lift_read
#print axioms lift_germ
#print axioms change_smooth
#print axioms change_deriv
end Knot036.Chart
end
