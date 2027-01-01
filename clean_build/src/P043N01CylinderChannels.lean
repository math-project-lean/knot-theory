import P053N12OriginalCylinderNativeMeasure
import P053N12OriginalCylinderNativeWeights

import P039ActualCapChannel

/-! Both actual original cylinders with their unchanged original atlases,
metrics, flat coefficients, genuine Hodge targets and normalized physical
native measures. The N01 weight is constructed explicitly at the same B.
No independent analytic channel or norm is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CylinderChannels
open NativePositiveWeights P037OriginalFlat P037ActualNative P039FlatSignedSource P036OriginalTargetDensity
open P039OriginalChannelOperator P037IncomingAuxiliary P043N01
open Geometry Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open Geometry.GG41IncomingMeasure Geometry.GG41OutgoingPhysicalMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local instance : MeasurableSpace IncomingBoundary := borel _
local instance : BorelSpace IncomingBoundary := ⟨rfl⟩
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "L" => P037ProductOriented.incomingCylinderLaws
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => nativeCoefficients x d S hS hAb anchor A
local notation "nativeCharts" => P037OrientedGeometry.charts SphereTimeModel
  incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData
local notation "nativeCovers" => P037OrientedGeometry.charts_cover SphereTimeModel
  incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover

def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel where
  Base := IncomingCylinder
  atlas := A
  dimension_four := rfl
  atlasLaws := L
  colour := V
  colourNormed := fun _ => inferInstance
  colourInner := fun _ => inferInstance
  adjoint := Bc
  connection := coefficients x d S hS hAb anchor A g
  metric := g
  reference_smooth := coefficients_smooth x d S hS hAb anchor A g
  lc_smooth := christoffel_smooth x d S hS hAb anchor A g
  actual_first_covariant := first_arrow x d S hS hAb anchor A g
  measure := physicalNativeMeasure x d n hn S hS
  finite_on_compacts := physicalNativeMeasure_finite x d n hn S hS
  ordered := nativeOrdered x d S hS hAb anchor A
  alternating2 := nativeAlternating x d S hS hAb anchor A 2
  hodge := P039ActualCapHodge.auxiliaryData x d S hS hAb anchor hn B .incomingCylinder
  hodgeLaws := P039ActualCapHodge.auxiliaryLaws x d S hS hAb anchor hn B .incomingCylinder
  weight := weight B.gamma delta mu

def coefficientLaws (delta mu : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B delta mu).atlas
    (channel x d n hn S hS hAb anchor B delta mu).atlasLaws
    (channel x d n hn S hS hAb anchor B delta mu).colour
    (channel x d n hn S hS hAb anchor B delta mu).adjoint :=
  nativeCoefficientLaws x d S hS hAb anchor A L

def weightedCore (delta mu : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B delta mu)
    (coefficientLaws x d n hn S hS hAb anchor B delta mu)

theorem weight_value (delta mu : ℝ) (p : IncomingCylinder) :
    (channel x d n hn S hS hAb anchor B delta mu).weight.val p=
      signedCylinderValue B.gamma delta mu p.2 := rfl

theorem weight_common_band (delta mu : ℝ) (p : IncomingCylinder)
    (hp : p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3)) :
    (channel x d n hn S hS hAb anchor B delta mu).weight.val p=Real.exp (-delta*p.2) :=
  signedCylinderValue_common_band B.gamma_pos delta mu hp

end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "L" => P037ProductOriented.outgoingCylinderLaws x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => nativeCoefficients x d S hS hAb anchor A
local notation "nativeCharts" => P037OrientedGeometry.charts OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn)
local notation "nativeCovers" => P037OrientedGeometry.charts_cover OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn)
  (outgoingCylinderCharts_cover x d hn)
def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel where
  Base := OutgoingCylinder x d n
  atlas := A
  dimension_four := rfl
  atlasLaws := L
  colour := V
  colourNormed := fun _ => inferInstance
  colourInner := fun _ => inferInstance
  adjoint := Bc
  connection := coefficients x d S hS hAb anchor A g
  metric := g
  reference_smooth := coefficients_smooth x d S hS hAb anchor A g
  lc_smooth := christoffel_smooth x d S hS hAb anchor A g
  actual_first_covariant := first_arrow x d S hS hAb anchor A g
  measure := physicalNativeMeasure x d n hn S anchor B
  finite_on_compacts := physicalNativeMeasure_finite x d n hn S anchor B
  ordered := nativeOrdered x d S hS hAb anchor A
  alternating2 := nativeAlternating x d S hS hAb anchor A 2
  hodge := P039ActualCapHodge.auxiliaryData x d S hS hAb anchor hn B .outgoingCylinder
  hodgeLaws := P039ActualCapHodge.auxiliaryLaws x d S hS hAb anchor hn B .outgoingCylinder
  weight := weight x d n hn B.gamma delta mu

def coefficientLaws (delta mu : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B delta mu).atlas
    (channel x d n hn S hS hAb anchor B delta mu).atlasLaws
    (channel x d n hn S hS hAb anchor B delta mu).colour
    (channel x d n hn S hS hAb anchor B delta mu).adjoint :=
  nativeCoefficientLaws x d S hS hAb anchor A L

def weightedCore (delta mu : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B delta mu)
    (coefficientLaws x d n hn S hS hAb anchor B delta mu)

theorem weight_value (delta mu : ℝ) (p : OutgoingCylinder x d n) :
    (channel x d n hn S hS hAb anchor B delta mu).weight.val p=
      signedCylinderValue B.gamma delta mu p.2 := rfl

theorem weight_common_band (delta mu : ℝ) (p : OutgoingCylinder x d n)
    (hp : p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3)) :
    (channel x d n hn S hS hAb anchor B delta mu).weight.val p=Real.exp (-delta*p.2) :=
  signedCylinderValue_common_band B.gamma_pos delta mu hp

end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CylinderChannels
