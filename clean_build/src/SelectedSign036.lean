import P053N12OriginalNativeCompleteness
import AxialDet036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 830000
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

private theorem compare_signs (u v t : ℝ)
    (hu : 0 < axis953Sign t * u)
    (hs : nativeScalarOrientationSign u = nativeScalarOrientationSign v)
    (hv : v ≠ 0) : 0 < (if t < 0 then (-1:ℝ) else 1) * v := by
  unfold nativeScalarOrientationSign at hs
  unfold axis953Sign at hu
  by_cases ht : t < 0
  · rw [if_pos ht,neg_one_mul] at hu ⊢
    have hu' : ¬0 < u := by linarith
    rw [if_neg hu'] at hs
    by_contra h
    have hv' : 0 < v := by rcases lt_or_gt_of_ne hv with h|h <;> linarith
    rw [if_pos hv'] at hs
    norm_num at hs
  · rw [if_neg ht,one_mul] at hu ⊢
    rw [if_pos hu] at hs
    by_contra h
    rw [if_neg h] at hs
    norm_num at hs

include hS pos in
theorem selected_basis_positive (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩)))
    (p : Completion.Surface d.disk) (hp : (VΣ) p ∈ ((sChart) s).target)
    (hz : (gΣ ((tau) s a)) ((sc) s p) ∈ (A).domain i) :
    letI := S.completion.surfaceCharts
    0 < (if (tau) s a < 0 then (-1:ℝ) else 1) *
      (gForm) p (surfB S.completion ((ccT) s) p hp) := by
  letI := S.completion.surfaceCharts
  letI := S.completion.ambientCharts
  have hd := P026AxisCurvature.selectedRetained_domain x d S hn w.Q.D7 i s a hi _ hz
  have hu := OriginalFrame809.retained809_normalized_positive x d n S hn
    w.Q.D7.charts.beta s a _ hd
  have hc : PositiveNormalChartCondition S.completion ((ccT) s) := by
    change PositiveNormalChartCondition S.completion (S.atlas.charts s).chart
    rw [hS.atlasReduction.1 s]
    exact pos.1 s
  have haxis := surfaceCoordinate_axis x d n S s p hp
  have hu' : 0 < axis953Sign ((tau) s a) *
      normalAmbientOrientationCoefficient S.completion ((ccT) s) ((sc) s p) := by
    dsimp only at hu
    rw [ContinuousLinearEquiv.symm_apply_apply] at hu
    unfold retained984Weight at hu
    rw [normalUniformizingCoordinates_eq_self_of_axis n _ haxis] at hu
    exact hu
  have hs := positiveNormalChart_basis_sign S.completion ((ccT) s) hc p hp
  have hu'' : 0 < axis953Sign ((tau) s a) *
      (S.completion.ambientOrientation.topForm ((VΣ) p))
        (NativeActualSurfaceCoordinateDerivative.chartAmbientBasis S.completion ((ccT) s) p hp) := by
    rw [← normalAmbientCoefficient_eq_basis]
    exact hu'
  exact compare_signs _ _ _ hu'' hs
    (NativeActualSurfaceCoordinateDerivative.surfaceCoordinateBasis_topForm_ne_zero S.completion ((ccT) s) p hp)

#print axioms selected_basis_positive
end Knot036.Chart
end
