import P053N12OriginalNativeCompleteness
import SurfaceSplit036
import AxisReadColour036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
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

local notation "I" => (Label (A) × Fin 12)


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian

local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature

local notation "site" => w.Q.D7.charts.finite.index

open Manifold P044SurfaceExtension P044CompactIntegral P044CompactSource P044NativeSurface P044SelectedSurface
open scoped Manifold
local notation "ch" => P044GlobalColour.c_form x d n S hS
local notation "sc" => surfaceCoordinate x d n S
local notation "onΣ" => Retained x d n S
local notation "atΣ" => retainedPullback x d n S (ch)
local notation "wtΣ" => retained984Weight x d n S
local notation "gΣ" => retained950NativeGauge
local notation "sChart" => fun t => (S.atlas.charts t).chart.chart
local notation "VΣ" => Completion.surfaceMap d.disk

theorem retained_form_scalar (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩)))
    (r : (onΣ)) (hp : (VΣ) r.val ∈ ((sChart) s).target)
    (hz : gΣ ((wtΣ) s a.val) ((sc) s r.val) ∈ (A).domain i) (v : Fin 2 → Axis2) :
    ((atΣ) r.val v).re = formScalar036
      (selectedSurfaceCoefficient x d n S hS hAb pos anchor hn w.Q hR i s a r.val v) := by
  have hs := selectedSurfaceCoefficient_eq x d n S hS hAb pos anchor hn w.Q hR i s a hi r.val v hz
  have hc := all_chart_readback x d n S hS s r.val hp v
  have hu := normalized_local_surface_pullback x d n S (nativeOriginalSurfaceCurvature x d n S hS) r v
  have hr := retainedPullback_apply x d n S (ch) r v
  have hk : (atΣ) r.val v = Complex.I * -(nativeOriginalSurfaceCurvature x d n S hS r.val v) /
      (2 * (Real.pi:ℂ)) := hr.trans hu
  exact (congrArg Complex.re hk).trans <|
    (P044OriginalSurface.chern_negative_real _).trans <|
      (congrArg (fun c : ℂ => c.im / (2 * Real.pi)) hc.symm).trans
        (congrArg formScalar036 hs).symm

#print axioms retained_form_scalar
end Knot036.Chart
end
