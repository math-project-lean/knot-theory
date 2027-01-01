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
import ActualFrameSplit036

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
local notation "Σ₀" => actualTwoCapDivisor x d S.completion
local notation "ix" => w.Q.D7.charts.finite.index

private theorem openAxisSlice (D : Set Plane) (m : ℕ) (hD : IsOpen D) :
    IsOpen {u : Axis2 | axisBase u ∈ D ∧ m ≠ 1} := by
  by_cases h : m = 1
  · simp only [h, ne_eq, not_true_eq_false, and_false, Set.setOf_false, isOpen_empty]
  · have he : {u : Axis2 | axisBase u ∈ D ∧ m ≠ 1} = axisBase ⁻¹' D :=
      Set.ext fun _ => ⟨fun hu => hu.1, fun hu => ⟨hu,h⟩⟩
    rw [he]
    exact hD.preimage axisBase_continuous

private theorem imageAxisSlice (Y : Type*) (D : Set Plane) (m : ℕ)
    (p : Plane → Y) (T : Set Y)
    (fixed : ∀ z ∈ D, p z ∈ T ↔ axisBase (planeFirst z) = z ∧ m ≠ 1) :
    (fun u => p (axisBase u)) '' {u : Axis2 | axisBase u ∈ D ∧ m ≠ 1} =
      T ∩ (p '' D) := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(fixed _ hu.1).mpr ⟨congrArg axisBase (planeFirst_left u),hu.2⟩,
      axisBase u,hu.1,rfl⟩
  · rintro ⟨hy,z,hz,rfl⟩
    obtain ⟨ha,hm⟩ := (fixed z hz).mp hy
    exact ⟨planeFirst z,⟨ha.symm ▸ hz,hm⟩,congrArg p ha⟩

private theorem injAxisSlice (Y : Type*) (D : Set Plane) (m : ℕ)
    (p : Plane → Y) (δ : ZMod m → Plane → Plane)
    (fibres : ∀ z t, z ∈ D → t ∈ D → (p z = p t ↔ ∃ k, δ k z = t))
    (zero : ∀ z ∈ D, δ 0 z = z)
    (turns : ∀ k, k ≠ 0 → Set.EqOn (δ k) (turnBy m k) D) :
    Set.InjOn (fun u => p (axisBase u)) {u : Axis2 | axisBase u ∈ D ∧ m ≠ 1} := by
  intro u hu v hv h
  obtain ⟨k,hk⟩ := (fibres (axisBase u) (axisBase v) hu.1 hv.1).mp h
  have he : δ k (axisBase u) = axisBase u := by
    by_cases h0 : k = 0
    · subst k
      exact zero _ hu.1
    · exact (turns k h0 hu.1).trans (rot_base _ _ _ (turn_matrix m k) u)
  exact (planeFirst_left u).symm.trans
    ((congrArg planeFirst (he.symm.trans hk)).trans (planeFirst_left v))

private theorem openAxisOverlap (Y : Type*) [TopologicalSpace Y]
    (D : Set Plane) (m : ℕ) (p : Plane → Y) (T U W : Set Y)
    (hD : IsOpen D) (hp : ContinuousOn p D) (hU : IsOpen U)
    (imageEq : (fun u => p (axisBase u)) '' {u : Axis2 | axisBase u ∈ D ∧ m ≠ 1} =
      T ∩ (p '' D)) :
    W = T ∩ U → IsOpen ({u : Axis2 | axisBase u ∈ D ∧ m ≠ 1} ∩
      ((fun u => p (axisBase u)) ⁻¹' W)) := by
  intro hW
  subst W
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have hc : ContinuousAt (fun v => p (axisBase v)) u :=
    (hp.continuousAt (hD.mem_nhds hu.1.1)).comp axisBase_continuous.continuousAt
  have hUu : p (axisBase u) ∈ U := hu.2.2
  filter_upwards [(openAxisSlice D m hD).mem_nhds hu.1,hc (hU.mem_nhds hUu)] with v hv hv'
  have hvT : p (axisBase v) ∈ T ∩ (p '' D) :=
    by rw [← imageEq]; exact ⟨v,hv,rfl⟩
  exact ⟨hv,hvT.1,hv'⟩

private theorem bijAxisOverlap (Y : Type*) (D E : Set Axis2) (p q : Axis2 → Y)
    (f g : Axis2 → Axis2) (hi : Set.InjOn p D) (hj : Set.InjOn q E)
    (hf : ∀ u ∈ D ∩ (p ⁻¹' (q '' E)), f u ∈ E ∧ q (f u) = p u)
    (hg : ∀ v ∈ E ∩ (q ⁻¹' (p '' D)), g v ∈ D ∧ p (g v) = q v) :
    Set.BijOn f (D ∩ (p ⁻¹' (q '' E))) (E ∩ (q ⁻¹' (p '' D))) := by
  refine ⟨fun u hu => ⟨(hf u hu).1,u,hu.1,(hf u hu).2.symm⟩,?_,?_⟩
  · intro u hu v hv he
    exact hi hu.1 hv.1 ((hf u hu).2.symm.trans ((congrArg q he).trans (hf v hv).2))
  · intro v hv
    have hmem : g v ∈ D ∩ (p ⁻¹' (q '' E)) := ⟨(hg v hv).1,v,hv.1,(hg v hv).2.symm⟩
    exact ⟨g v,hmem,hj (hf _ hmem).1 hv.1 ((hf _ hmem).2.trans (hg v hv).2)⟩

def axis_domain (i : (A).Chart) : Set Axis2 :=
  {u | axisBase u ∈ (A).domain i ∧ (A).order i ≠ 1}

def axis_project (i : (A).Chart) (u : Axis2) : ActualTwoCapAttachment x d S.completion :=
  (proj) i (axisBase u)

local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w

def axis_overlap (i j : (A).Chart) : Set Axis2 :=
  (au) i ∩ ((ap) i ⁻¹' ((ap) j '' (au) j))

def axis_change (i j : (A).Chart) (u : Axis2) : Axis2 :=
  Function.invFunOn ((ap) j) ((au) j) ((ap) i u)

local notation "oa" => axis_overlap x d n S anchor hn w
local notation "ac" => axis_change x d n S anchor hn w

theorem axis_domain_open (i : (A).Chart) : IsOpen ((au) i) := by
  k036_bind openAxisSlice from_slots [(A).domain i, (A).order i, (A).domain_open i]

theorem native_is_fixed (h3 : 2 < n) (i : (A).Chart) (z : Plane)
    (hz : z ∈ (A).domain i) :
    (proj) i z ∈ (Σ₀) ↔ axisBase (planeFirst z) = z ∧ (A).order i ≠ 1 := by
  have hp := w.Q.D7.charts.axis_exact i z hz
  k036_done hp.trans (domain_type x d n hn S h3 w.Q.D7.charts.beta ((ix) i) z)

theorem native_axis_image (h3 : 2 < n) (i : (A).Chart) :
    (ap) i '' (au) i = (Σ₀) ∩ ((proj) i '' (A).domain i) := by
  k036_bind imageAxisSlice (ActualTwoCapAttachment x d S.completion) from_slots
    [(A).domain i, (A).order i, (proj) i, (Σ₀), native_is_fixed x d n S anchor hn w h3 i]

theorem axis_project_inj (i : (A).Chart) :
    Set.InjOn ((ap) i) ((au) i) := by
  k036_bind injAxisSlice (ActualTwoCapAttachment x d S.completion) from_slots
    [(A).domain i, (A).order i, (proj) i, (A).deck i,
     (A).projection_fibres i, (A).deck_zero i, original_turn x d n S anchor hn w i]

theorem overlap_open (h3 : 2 < n) (i j : (A).Chart) :
    IsOpen ((oa) i j) := by
  have hU := (A).projection_open j _ ((A).domain_open j) (Set.Subset.refl _)
  k036_bind openAxisOverlap (ActualTwoCapAttachment x d S.completion) ((A).domain i) from_slots
    [(A).order i, (proj) i, (Σ₀), (proj) j '' (A).domain j, (ap) j '' (au) j,
     (A).domain_open i, (A).projection_continuous i, hU,
     native_axis_image x d n S anchor hn w h3 i,
     native_axis_image x d n S anchor hn w h3 j]

theorem axis_change_read (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    (ac) i j u ∈ (au) j ∧ (ap) j ((ac) i j u) = (ap) i u :=
  Function.invFunOn_pos hu.2

theorem change_bijOn (i j : (A).Chart) : Set.BijOn ((ac) i j) ((oa) i j) ((oa) j i) := by
  k036_bind bijAxisOverlap (ActualTwoCapAttachment x d S.completion) from_slots
    [(au) i, (au) j, (ap) i, (ap) j, (ac) i j, (ac) j i,
     axis_project_inj x d n S anchor hn w i, axis_project_inj x d n S anchor hn w j,
     axis_change_read x d n S anchor hn w i j, axis_change_read x d n S anchor hn w j i]

#print axioms axis_domain
#print axioms axis_project
#print axioms axis_overlap
#print axioms axis_change
#print axioms axis_domain_open
#print axioms native_is_fixed
#print axioms native_axis_image
#print axioms axis_project_inj
#print axioms overlap_open
#print axioms axis_change_read
#print axioms change_bijOn
end Knot036.Chart
end
