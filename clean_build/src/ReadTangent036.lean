import SectorFinitePart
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
import ChartRepresentation036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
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
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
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
local notation "E₀" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

local notation "cl" => localCartan x d n S hS hAb pos anchor hn w hR
local notation "site" => w.Q.D7.charts.finite.index
local notation "fieldK" => (N).D32.curvature
local notation "fibre" => fun i => fun y => (cl) i y (unit 0) (unit 1)

open Manifold P044SurfaceExtension P044CompactIntegral P044CompactSource P044NativeSurface P044SelectedSurface
open scoped Manifold
local notation "ch" => P044GlobalColour.c_form x d n S hS
local notation "sc" => surfaceCoordinate x d n S
local notation "dsc" => surfaceCoordinateDerivative x d n S
local notation "onΣ" => Retained x d n S
local notation "atΣ" => retainedPullback x d n S (ch)
local notation "wtΣ" => retained984Weight x d n S
local notation "gΣ" => retained950NativeGauge
local notation "sChart" => fun t => (S.atlas.charts t).chart.chart
local notation "VΣ" => Completion.surfaceMap d.disk

open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029 ActualNormalChartThomIntegral ActualNormalSurfaceOrientation
open KnotHolonomy.ContractRevision20261025
local notation "surfB" => NativeActualSurfaceCoordinateDerivative.surfaceCoordinateBasis
local notation "gForm" => S.completion.surfaceOrientation.topForm
local notation "ccT" => fun s => (S.atlas.charts s).chart
local notation "tau" => fun s => fun a : retained949Domain x d n S s => (wtΣ) s a.val
local notation "mChart" => fun s => fun a : retained949Domain x d n S s => ((gΣ ((tau) s a)).toContinuousLinearMap)

def gauge_surface (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (p : Completion.Surface d.disk) : Plane :=
  gΣ ((tau) s a) ((sc) s p)

def plane_surface (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (p : Completion.Surface d.disk) : Axis2 :=
  planeFirst (gauge_surface x d n S s a p)

def tangent_surface (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (p : Completion.Surface d.disk) : Axis2 →L[ℝ] Plane :=
  ((mChart) s a).comp ((dsc) s p)

def source_orientation (p : Completion.Surface d.disk) (D₀ : Axis2 →L[ℝ] Axis2) : ℝ := by
  letI := S.completion.surfaceCharts
  exact if 0 < (gForm) p (fun j => D₀ ((EuclideanSpace.basisFun (Fin 2) ℝ) j))
        then 1 else -1

local notation "psc" => plane_surface x d n S
local notation "zsc" => gauge_surface x d n S
local notation "liftP" => tangent_surface x d n S
local notation "sigΩ" => source_orientation x d n S
local notation "eu" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem surface_on_plane (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (p : Completion.Surface d.disk) (hp : (VΣ) p ∈ ((sChart) s).target) :
    axisBase ((psc) s a p) = (zsc) s a p :=
  planeFirst_right _ (gauge_tangent _ _ (surfaceCoordinate_axis x d n S s p hp))

theorem surface_plane_inj (s : Completion.Surface d.disk) (a : retained949Domain x d n S s) :
    Set.InjOn ((psc) s a) ((VΣ) ⁻¹' ((sChart) s).target) := by
  intro p hp q hq h
  have hh : (zsc) s a p = (zsc) s a q :=
    (surface_on_plane x d n S s a p hp).symm.trans ((congrArg axisBase h).trans
      (surface_on_plane x d n S s a q hq))
  have hz : (sc) s p = (sc) s q := (gΣ ((tau) s a)).injective hh
  letI := S.completion.surfaceCharts
  letI := S.completion.ambientCharts
  apply S.completion.surfaceEmbedding.isEmbedding.injective
  exact ((sChart) s).symm.injOn hp hq hz

include hS pos in
theorem surface_sign_det (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩)))
    (p : Completion.Surface d.disk) (hp : (VΣ) p ∈ ((sChart) s).target)
    (hz : (zsc) s a p ∈ (A).domain i) (D₀ : Axis2 →L[ℝ] Axis2) :
    |(planeFirst.comp (((liftP) s a p).comp D₀)).det| =
      (sigΩ) p D₀ * (planeFirst.comp (((liftP) s a p).comp D₀)).det := by
  letI := S.completion.surfaceCharts
  let b := surfB S.completion ((ccT) s) p hp
  have hP := selected_basis_positive x d n S hS pos anchor hn w i s a hi p hp hz
  have hB (j : Fin 2) :
      (dsc) s p (b j) = (EuclideanSpace.basisFun (Fin 4) ℝ) ⟨j.val,by omega⟩ := by
    k036_done NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_basis
      S.completion ((ccT) s) p hp j
  have h₀ : (liftP) s a p (b 0) = (if (tau) s a < 0 then (-1:ℝ) else 1) • unit 0 := by
    change (gΣ ((tau) s a)) ((dsc) s p (b 0)) = _
    rw [hB]
    k036_done gauge_basis_first ((tau) s a)
  have h₁ : (liftP) s a p (b 1) = unit 1 := by
    change (gΣ ((tau) s a)) ((dsc) s p (b 1)) = _
    rw [hB]
    k036_done gauge_basis_second ((tau) s a)
  k036_done framed_orientation b ((gForm) p) ((liftP) s a p) ((tau) s a) h₀ h₁ hP D₀

theorem form_plane_det (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩)))
    (r : (onΣ)) (hp : (VΣ) r.val ∈ ((sChart) s).target)
    (hz : (zsc) s a r.val ∈ (A).domain i) (D₀ : Axis2 →L[ℝ] Axis2) :
    ((atΣ) r.val (fun j => D₀ ((eu) j))).re =
      (planeFirst.comp (((liftP) s a r.val).comp D₀)).det *
        formScalar036 ((fibre) i ((zsc) s a r.val)) := by
  let R := (((liftP) s a r.val).comp D₀)
  have ht (u : Axis2) : normalProjection (R u) = 0 :=
    gauge_tangent ((tau) s a) _ (surfaceCoordinateDerivative_tangent x d n S s r.val hp (D₀ u))
  have hr := retained_form_scalar x d n S hS hAb pos anchor hn w hR i s a hi r hp hz
    (fun j => D₀ ((eu) j))
  have hj := tangential_scalar ((E₀) i) ((fieldK) i ((zsc) s a r.val)) R ht
  k036_done hr.trans hj

#print axioms gauge_surface
#print axioms plane_surface
#print axioms tangent_surface
#print axioms source_orientation
#print axioms surface_on_plane
#print axioms surface_plane_inj
#print axioms surface_sign_det
#print axioms form_plane_det
end Knot036.Chart
end
