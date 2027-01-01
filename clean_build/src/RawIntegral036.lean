import ExitRead036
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

theorem raw_chart_integral (i : rawI) (f : OO → ℝ) (hf : Continuous f) : letI := c₂
    (∫ x in ((CS) i).source, f x ∂(μ₂)) =
      ∫ z in ((CS) i).target, (rawD) i z * f (((CS) i).symm z) := by
  letI := c₂
  letI := smoothO
  exact chart_integral (CS) (rawD) (μ₂) (underlying_volume x d n hn S hS anchor B)
    i (density4_cont.comp_continuousOn ((gRaw).smooth i).continuousOn)
    (fun z hz => density4_pos _ ((gRaw).symmetric i z hz) ((gRaw).positive i z hz)) f hf

theorem raw_weight_read (i : rawI) : letI := c₂; letI := smoothO
    ∀ (a : NForm OO 4) (w : OO → ℝ),
      Continuous (fun p => w p * top_reading (nc) (Mρ) a.val p) →
      (∀ p, w p * top_reading (nc) (Mρ) a.val p ≠ 0 → p ∈ ((CS) i).source) →
      (∫ p, w p * top_reading (nc) (Mρ) a.val p ∂(μ₂)) =
      ∫ z in ((CS) i).target, w (((CS) i).symm z) * ((σ) i z * (coord ((CS) i) a.val z unit).re) := by
  letI := c₂
  letI := smoothO
  intro a w hc hs
  have he := raw_chart_integral x d n hn S hS anchor B i _ hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => not_ne_iff.mp (fun h => hp (hs p h)))] at he
  refine he.trans ?_
  refine setIntegral_congr_fun ((CS) i).open_target.measurableSet ?_
  intro z hz
  dsimp only
  rw [← exit_read x d n hn S hS anchor B a.val i z hz,mul_left_comm]

#print axioms raw_chart_integral
#print axioms raw_weight_read
end Knot036.Tail
end
