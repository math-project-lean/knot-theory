import ChartFinite036
import PositiveQuotient036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment
open P037NativeAtlas
open P037ActualNative
open P037OriginalFlat
open P037IncomingGeometry
open P037IncomingAuxiliary
open Geometry.GG41Original
open GG40OutgoingAuxiliary
open Geometry.GG40OutgoingAuxiliary
open P053
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort
open P037Postings
open Geometry.GG26CanonicalFibre
open P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "NN" => ActualIncomingNativeCap x d
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "π₁" => physicalProjection x d n
local notation "π₂" => outgoingNativeToPhysical x d n hn
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local notation "μ₂" => actualGG40NativeSeamMeasure x d n hn S anchor B
local notation "nu₁" => Measure.map (π₁) ((↑n : ENNReal)⁻¹ • (μ₁))
local notation "nu₂" => Measure.map (π₂) ((↑n : ENNReal)⁻¹ • (μ₂))
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "g₂" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "A₂" => P043OutgoingPhysical.atlas x d n hn S anchor B hS
local notation "CS" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "CV" => P037OutgoingAtlas.charts_cover x d n hn S anchor B
local notation "gRaw" => P037OutgoingMetric.nativeMetric x d n hn S anchor B hS
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "oc" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D₂" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "a0" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "a1" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "ad" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS

local notation "yu" => 𝓘(ℝ,Plane)
local notation "Mρ" => fun (i : sel) (z : Plane) => density4 ((g₂).tensor i z)
local notation "rawI" => (↥(nativeAuxCapInterior x d n) ⊕ (OutgoingChartIndex x d n hn × ℝ))
local notation "rawD" => fun (i : rawI) (z : Plane) => density4 ((gRaw).tensor i z)
local notation "σ" => P037OutgoingCalibration.coordinateSign x d n hn
local notation "cali" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS

theorem exit_positive : letI := c₂; letI := smoothO
    positive_coords (nc) (Mρ) := by
  letI := c₂
  letI := smoothO
  exact positive_quotient (nc) (F) (D₂) (g₂)

theorem exit_volume : letI := c₂
    volume_charts (nc) (Mρ) (μ₂) := by
  letI := c₂
  exact outgoing_native x d n hn S hS anchor B

theorem underlying_volume : letI := c₂
    volume_charts (CS) (rawD) (μ₂) := by
  letI := c₂
  have hm := P053E29Cap.nativeChart_measure x d S hS anchor hn B AuxiliaryComponent.outgoingCap
  exact raw_measure (CS) (CV) (gRaw) (μ₂) hm

include hS in
theorem exit_finite : IsFiniteMeasureOnCompacts (μ₂) := by
  letI := c₂
  letI := smoothO
  exact chart_finite (nc) (Mρ) (exit_positive x d n hn S hS anchor B) (μ₂)
    (exit_volume x d n hn S hS anchor B)

include hS in
theorem exit_open_pos : Measure.IsOpenPosMeasure (μ₂) := by
  letI := c₂
  letI := smoothO
  exact chart_positive (nc) (Mρ) (exit_positive x d n hn S hS anchor B) (μ₂)
    (exit_volume x d n hn S hS anchor B)

#print axioms exit_positive
#print axioms exit_volume
#print axioms underlying_volume
#print axioms exit_finite
#print axioms exit_open_pos
end Knot036.Tail
end
