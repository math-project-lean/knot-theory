import K036ExplicitApplication
import SheetPartition036
import NaturalFrame036
import FoldSheet036
import RowsIntegrable036
import ReadTangent036
import SurfaceRegion036
import SurfaceRows036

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
local notation "onΣ" => Retained x d n S
local notation "wtΣ" => retained984Weight x d n S
local notation "gΣ" => retained950NativeGauge

open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029 ActualNormalChartThomIntegral ActualNormalSurfaceOrientation
open KnotHolonomy.ContractRevision20261025
local notation "tau" => fun s => fun a : retained949Domain x d n S s => (wtΣ) s a.val

local notation "psc" => plane_surface x d n S
local notation "zsc" => gauge_surface x d n S

open GP031050 GP031047 Geometry.GG02.FieldTransport809
local notation "atIn" => retainedInDivisor x d S.completion
local notation "pa" => patch (A)
local notation "co" => chart_scalar (A)

open SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open P044IntegrationGeometry EndpointIndexContracts
local notation "colD" => colour_row x d n S hS hAb pos anchor hn w hR

local notation "cw" => surface_weight x d n S anchor hn w
local notation "𝒰" => surface_region x d n S anchor hn w
open Geometry.GG02.NormalizedFamily809

private theorem read_weight_region {X Y : Type*} {D : X → Prop} {B : Y → Prop}
    (f : Subtype D → Subtype B) (U : Set Plane) (proj : Plane → Y)
    (R : Set X) (g : X → Plane) (p : X)
    (h : ∃ hp : D p, ∃ z ∈ U, proj z = (f ⟨p,hp⟩).val)
    (readAt : ∀ z ∈ U, ∀ r : Subtype D, proj z = (f r).val → r.val ∈ R ∧ z = g r.val) :
    p ∈ R :=
  h.elim fun hp he => he.elim fun z hz => (readAt z hz.1 ⟨p,hp⟩ hz.2).1

theorem region_of_weight (l : Label (A)) (s : Completion.Surface d.disk)
    (a : retained949Domain x d n S s) (hi : (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩)))
    (p : Completion.Surface d.disk) (hw : (cw) l p ≠ 0) :
    p ∈ (𝒰) ((pa) l) s a := by
  let i := (pa) l
  have h := k036_call (weight_preimage x d n S anchor hn w) [l,p,hw]
  have hread := k036_call (region_preimage x d n S anchor hn w) [i,s,a,hi]
  k036_bind (read_weight_region (atIn)) from_slots
    [(A).domain i,(A).projection i,(𝒰) i s a,(zsc) s a,p,h,hread]

private theorem sheet_factor_ne_zero (j : ℕ) (c b : ℝ)
    (h : (if j = 1 then 0 else rowColour c b) ≠ 0) : b ≠ 0 := by
  intro hb
  apply h
  simp [hb,rowColour]

private theorem read_sheet_point {X Y : Type*} {D : X → Prop} {B : Y → Prop}
    (f : Subtype D → Subtype B) (P : Set X) (g : X → Plane)
    (U : Set Plane) (u : Axis2) (v : Y) (hz : axisBase u ∈ U)
    (h : ∃ r : Subtype D, r.val ∈ P ∧ axisBase u = g r.val ∧ v = (f r).val) :
    ∃ p : X, (D p ∧ p ∈ P ∧ g p ∈ U) ∧ planeFirst (g p) = u := by
  have he := h.choose_spec.2.1
  exact ⟨h.choose.val,⟨h.choose.property,h.choose_spec.1,he ▸ hz⟩,
    (congrArg planeFirst he.symm).trans (planeFirst_left u)⟩

theorem point_of_sheet (l : Label (A)) (s : Completion.Surface d.disk)
    (a : retained949Domain x d n S s) (hi : (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩)))
    (u : Axis2) (hu : (colD) l u ≠ 0) :
    ∃ p ∈ (𝒰) ((pa) l) s a, (psc) s a p = u := by
  let i := (pa) l
  have hb : factor (A) l (axisBase u) ≠ 0 := by
    let c := formScalar036
      (localCartan x d n S hS hAb pos anchor hn w hR i (axisBase u) (unit 0) (unit 1))
    k036_bind sheet_factor_ne_zero from_slots [(A).order i,c,factor (A) l (axisBase u),hu]
  have hz : axisBase u ∈ (A).domain i := factor_support (A) l (subset_tsupport _ hb)
  have h := k036_call (every_retained_axis_point x d n S anchor hn w.Q)
    [i,s,a,hi,axisBase u,hz,gauge_axis ((tau) s a) u]
  k036_bind (read_sheet_point (atIn)) from_slots
    [Completion.surfaceMap d.disk ⁻¹' (S.atlas.charts s).chart.chart.target,
      (zsc) s a,(A).domain i,u,(A).projection i (axisBase u),hz,h]

private theorem read_region_projection {X Y : Type*} {D : X → Prop} {B : Y → Prop}
    (f : Subtype D → Subtype B) (P : Set X) (g : X → Plane)
    (r : Subtype D) (v : Y) (hr : r.val ∈ P)
    (hinj : Set.InjOn (fun p => planeFirst (g p)) P)
    (h : ∃ q : Subtype D, q.val ∈ P ∧ g r.val = g q.val ∧ v = (f q).val) :
    v = (f r).val := by
  have he : r = h.choose :=
    Subtype.ext (hinj hr h.choose_spec.1 (congrArg planeFirst h.choose_spec.2.1))
  exact h.choose_spec.2.2.trans (congrArg (fun t => (f t).val) he.symm)

theorem weight_in_region (l : Label (A)) (s : Completion.Surface d.disk)
    (a : retained949Domain x d n S s) (hi : (site) ((pa) l) = .inr (.inr (.inl ⟨s,a⟩)))
    (p : Completion.Surface d.disk) (hp : p ∈ (𝒰) ((pa) l) s a) :
    (cw) l p = factor (A) l ((zsc) s a p) := by
  let i := (pa) l
  let r : (onΣ) := ⟨p,hp.1⟩
  have ha : normalProjection ((gΣ ((tau) s a)).symm ((zsc) s a p)) = 0 := by
    have he := (gΣ ((tau) s a)).symm_apply_apply (surfaceCoordinate x d n S s p)
    exact (congrArg normalProjection he).trans (surfaceCoordinate_axis x d n S s p hp.2.1)
  have h := k036_call (every_retained_axis_point x d n S anchor hn w.Q)
    [i,s,a,hi,(zsc) s a p,hp.2.2,ha]
  have hv : (A).projection i ((zsc) s a p) = ((atIn) r).val := by
    k036_bind (read_region_projection (atIn)) from_slots
      [Completion.surfaceMap d.disk ⁻¹' (S.atlas.charts s).chart.chart.target,
        (zsc) s a,r,(A).projection i ((zsc) s a p),hp.2.1,surface_plane_inj x d n S s a,h]
  calc
    (cw) l p = (co) l ((atIn) r).val := weight_retained x d n S anchor hn w l r
    _ = (co) l ((A).projection i ((zsc) s a p)) := congrArg ((co) l) hv.symm
    _ = _ := chart_scalar_pull (A) l _ hp.2.2

#print axioms region_of_weight
#print axioms point_of_sheet
#print axioms weight_in_region
end Knot036.Chart
end
