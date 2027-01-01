import TailEntry
import ReverseCore
import ChartGradient
import NaturalLine
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 11000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
  SourceCapFilledChartedSpace SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OutgoingOriginalCap P037ActualNative P043RotationRestrictedCore

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "Ix" => P043OutgoingPhysical.ChartIndex x d n hn S anchor w.B hS
local notation "NChart" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "g" => P043OutgoingPhysical.metric x d n hn S anchor w.B hS
local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "i₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "changeAt" => P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS
local notation "domainAt" => P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS


private theorem refine_outgoing_window (q : actual962FullPiece x d n) (y : E4)
    (k : (A).Chart) (L : E4 ≃L[ℝ] E4)
    (hDomain : y ∈ domainAt q k)
    (hPositive : 0 < L.toLinearMap.det)
    (hDerivative : fderiv ℝ (changeAt q k) y = L.toContinuousLinearMap) :
    ∃ (i : Ix) (L : E4 ≃L[ℝ] E4),
      y ∈ domainAt q i.1 ∧ changeAt q i.1 y ∈ (NChart i).target ∧
      0 < L.toLinearMap.det ∧ fderiv ℝ (changeAt q i.1) y = L.toContinuousLinearMap := by
  letI := CS
  have hSource : param q y ∈ (C k).source := by
    k036_done hDomain.2.2
  have hTarget : changeAt q k y ∈ (C k).target := by
    k036_done (C k).map_source hSource
  let i : Ix := pointIndex (𝓡 4) C k (changeAt q k y) hTarget
  have hi : changeAt q k y ∈ (NChart i).target := by
    k036_done pointIndex_target (𝓡 4) C (outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B)
      (P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS)
      (P043OutgoingPhysical.base_add x d n hn S anchor w.B hS)
      (P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS) k (changeAt q k y) hTarget
  refine ⟨i, L, ?_⟩
  k036_done And.intro hDomain (And.intro hi (And.intro hPositive hDerivative))


theorem outgoing_window (p : nativeAuxCapInterior x d n) :
    let q : actual962FullPiece x d n := p
    let y := normalizedCenter x d n hn S q
    ∃ (i : Ix) (L : E4 ≃L[ℝ] E4),
      y ∈ domainAt q i.1 ∧ changeAt q i.1 y ∈ (NChart i).target ∧
      0 < L.toLinearMap.det ∧ fderiv ℝ (changeAt q i.1) y = L.toContinuousLinearMap := by
  letI := CS
  let q : actual962FullPiece x d n := p
  let y := normalizedCenter x d n hn S q
  have hCentre := P043GlobalCompactOutgoingEnergy.centre_read x d n S hn anchor w hS p
  have hy : y ∈ (D7 (.inl q)).native.domain (i₀) := by
    k036_done hCentre.1
  have hyChart : y ∈ (outgoing809NormalizedChart x d n S hn q).domain := by
    k036_done hy
  have hSign := P043RotationOutgoingPositiveParameter.sign_exists x d n hn S q y
  let b := hSign.choose
  have hb := hSign.choose_spec
  let k : (A).Chart := (.inl (capIndex x d n q), b)
  have hSource : param q y ∈ (C k).source :=
    by k036_done P043RotationOutgoingPositiveParameter.chart_source x d n hn S anchor w hS q b y hyChart hb
  have hParam := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q y hyChart
  have hDomain : y ∈ domainAt q k := by
    k036_done And.intro hy (And.intro hParam hSource)
  let L := P043RotationOutgoingPositiveParameter.coordinates x d n hn S q b
  have hPositive := P043RotationOutgoingPositiveParameter.positive x d n hn S q b y hyChart hb
  have hDerivative := P043RotationOutgoingPositiveParameter.chart_derivative x d n hn S anchor w hS
    q b y hyChart
  have hd : fderiv ℝ (changeAt q k) y = L.toContinuousLinearMap := by
    k036_done hDerivative
  exact refine_outgoing_window x d n hn S hS anchor w q y k L hDomain hPositive hd


theorem outgoing_metric_germ (q : actual962FullPiece x d n) (i : Ix)
    (z : E4) (hz : z ∈ domainAt q i.1) :
    ∀ᶠ y in 𝓝 z, ∀ v u : E4,
      (g).tensor i (changeAt q i.1 y)
        (fderiv ℝ (changeAt q i.1) y v) (fderiv ℝ (changeAt q i.1) y u) =
        (D8 (.inl q)).metric.tensor (i₀) y v u := by
  have hOpen := P043GlobalOutgoingChartMetric.copyDomain_open x d n hn S anchor w hS q i.1
  filter_upwards [hOpen.mem_nhds hz] with y hy
  intro v u
  k036_done P043GlobalOutgoingChartMetric.metric_pullback x d n hn S anchor w hS q i.1 y hy v u

#print axioms outgoing_window
#print axioms outgoing_metric_germ

end Knot036.Added
end
