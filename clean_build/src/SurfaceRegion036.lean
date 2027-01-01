import K036ExplicitApplication
import SectorFinitePart
import PatchScalar036
import SymbolTransport036
import FamilyTurns036
import SplitAction036
import SourceHue036
import CartanAngles036
import ColourModelAction036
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
import VirtualMoment036
import SheetOrbit036
import ReadTangent036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1410000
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

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature

local notation "site" => w.Q.D7.charts.finite.index

open Manifold P044SurfaceExtension P044CompactIntegral P044CompactSource P044NativeSurface P044SelectedSurface
open scoped Manifold
local notation "sc" => surfaceCoordinate x d n S
local notation "onΣ" => Retained x d n S
local notation "wtΣ" => retained984Weight x d n S
local notation "gΣ" => retained950NativeGauge
local notation "sChart" => fun t => (S.atlas.charts t).chart.chart
local notation "VΣ" => Completion.surfaceMap d.disk

open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029 ActualNormalChartThomIntegral ActualNormalSurfaceOrientation
open KnotHolonomy.ContractRevision20261025
local notation "ccT" => fun s => (S.atlas.charts s).chart
local notation "tau" => fun s => fun a : retained949Domain x d n S s => (wtΣ) s a.val
local notation "mChart" => fun s => fun a : retained949Domain x d n S s => ((gΣ ((tau) s a)).toContinuousLinearMap)

local notation "psc" => plane_surface x d n S
local notation "zsc" => gauge_surface x d n S
local notation "liftP" => tangent_surface x d n S

open GP031050 GP031047 Geometry.GG02.FieldTransport809
local notation "reg" => originalSurfacePortion x d S.completion
local notation "atIn" => retainedInDivisor x d S.completion
local notation "openΣ" => fun s => ((VΣ) ⁻¹' ((sChart) s).target)

def surface_region (i : (A).Chart) (s : Completion.Surface d.disk)
    (a : retained949Domain x d n S s) : Set (Completion.Surface d.disk) :=
  {p | p ∈ (reg) ∧ (VΣ) p ∈ ((sChart) s).target ∧ (zsc) s a p ∈ (A).domain i}

local notation "𝒰" => surface_region x d n S anchor hn w

theorem surface_region_open (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s) :
    IsOpen ((𝒰) i s a) := by
  letI := S.completion.surfaceCharts
  have ho : IsOpen ((openΣ) s) :=
    NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_domain_isOpen S.completion ((ccT) s)
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc : ContinuousAt ((sc) s) p :=
    (NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_smoothAt S.completion
      ((ccT) s) p hp.2.1).continuousAt
  have ht : ContinuousAt ((zsc) s a) p := (gΣ ((tau) s a)).continuous.continuousAt.comp hc
  exact inter_mem ((reg).isOpen.mem_nhds hp.1)
    (inter_mem (ho.mem_nhds hp.2.1) (ht ((A).domain_open i |>.mem_nhds hp.2.2)))

theorem surface_region_inj (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s) :
    Set.InjOn ((psc) s a) ((𝒰) i s a) :=
  (surface_plane_inj x d n S s a).mono (fun _ hp => hp.2.1)

theorem surface_plane_diff (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (p : Completion.Surface d.disk) (hp : (VΣ) p ∈ ((sChart) s).target) :
    letI := S.completion.surfaceCharts
    HasMFDerivAt (𝓡 2) (𝓡 2) ((psc) s a) p (planeFirst.comp ((liftP) s a p)) := by
  letI := S.completion.surfaceCharts
  have hs := (NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_smoothAt
     S.completion ((ccT) s) p hp).mdifferentiableAt (by simp)
  have hg := (hasMFDerivAt_iff_hasFDerivAt.mpr (((mChart) s a).hasFDerivAt (x := (sc) s p)))
  have ht := HasMFDerivAt.comp p hg hs.hasMFDerivAt
  have hu := (hasMFDerivAt_iff_hasFDerivAt.mpr (planeFirst.hasFDerivAt (x := (zsc) s a p)))
  k036_done HasMFDerivAt.comp p hu ht

theorem projection_axis_base (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩)))
    (z : Plane) (hz : z ∈ (A).domain i) (r : (onΣ))
    (hp : (A).projection i z = ((atIn) r).val) :
    axisBase (planeFirst z) = z := by
  have hd : (w.Q.D7.charts.chart i).projection z ∈
      KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001.actualTwoCapDivisor
        x d S.completion := by
    have he := GP031045ReadbackV2.original_physical_divisor_eq_registered x d S.completion
    have hr := (Set.ext_iff.mp he ((atIn) r).val).mp ((atIn) r).property
    exact Eq.mp (congrArg (fun y => y ∈
      KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001.actualTwoCapDivisor
        x d S.completion) hp.symm) hr
  have ha := (w.Q.D7.charts.axis_exact i z hz).mp hd
  have he := congrArg (fun j => z ∈ actual949NativeAxis x d n S
    (normalized809Origin x d n S j)) hi
  have hz0 : z 2 = 0 ∧ z 3 = 0 := Eq.mp he ha
  exact planeFirst_right z
    ((NativeAxisCurvatureUniqueness.normalProjection_eq_zero_iff z).mpr hz0)

private theorem region_gauge_normal (t : ℝ) (z : Plane) (h : axisBase (planeFirst z) = z) :
    normalProjection ((retained950NativeGauge t).symm z) = 0 :=
  (congrArg (fun y : Plane => normalProjection ((retained950NativeGauge t).symm y))
    h.symm).trans (gauge_axis t (planeFirst z))

private theorem region_readback {X Y : Type*} {B : Y → Prop}
    (f : X → Subtype B) (hf : Function.Injective f)
    (R P : X → Prop) (g : X → Plane) (U : Set Plane)
    (r : X) (z : Plane) (v : Y) (hr : R r) (hz : z ∈ U) (hp : v = (f r).val)
    (h : ∃ q, P q ∧ z = g q ∧ v = (f q).val) :
    (R r ∧ P r ∧ g r ∈ U) ∧ z = g r := by
  obtain ⟨q,hq,he,hv⟩ := h
  have hqr : q = r := hf (Subtype.ext (hv.symm.trans hp))
  subst q
  exact ⟨⟨hr,hq,he ▸ hz⟩,he⟩

theorem region_preimage (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩)))
    (z : Plane) (hz : z ∈ (A).domain i) (r : (onΣ))
    (hp : (A).projection i z = ((atIn) r).val) :
    r.val ∈ (𝒰) i s a ∧ z = (zsc) s a r.val := by
  have hzb := k036_call (projection_axis_base x d n S anchor hn w) [i,s,a,hi,z,hz,r,hp]
  have ha := region_gauge_normal ((tau) s a) z hzb
  have h := k036_call (every_retained_axis_point x d n S anchor hn w.Q) [i,s,a,hi,z,hz,ha]
  k036_bind (region_readback (atIn) (retainedInDivisor_open x d S.completion).injective)
    from_slots [fun q : (onΣ) => q.val ∈ (reg),
      fun q : (onΣ) => (VΣ) q.val ∈ ((sChart) s).target,
      fun q : (onΣ) => (zsc) s a q.val,
      (A).domain i,r,z,(A).projection i z,r.property,hz,hp,h]

#print axioms surface_region
#print axioms surface_region_open
#print axioms surface_region_inj
#print axioms surface_plane_diff
#print axioms projection_axis_base
#print axioms region_preimage
end Knot036.Chart
end
