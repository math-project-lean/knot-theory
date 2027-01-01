import P037ProductCalibrationData
import P037ActualCylinderMetrics
import P037ActualPhysicalFlat

/-! Actual positive refinements of the original two boundary/cylinder
atlases. The raw finite charts, true overlap arrows, prescribed original
boundary orientation, and positive raw time are all retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductOriented
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]

def outgoingBoundaryAtlas : NativeAtlasData (OutgoingBoundary x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact P037OrientedGeometry.atlas 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn) (P037ProductCalibration.outgoingBoundaryData x d n hn) (outgoingBoundaryCharts_cover x d hn)

theorem outgoingBoundaryAtlas_dimension : (outgoingBoundaryAtlas x d n hn).dimension=3 := rfl

def outgoingBoundaryLaws : NativeAtlasLaws (outgoingBoundaryAtlas x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact P037OrientedGeometry.laws 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn) (P037ProductCalibration.outgoingBoundaryData x d n hn) (outgoingBoundaryCharts_cover x d hn)

def outgoingCylinderAtlas : NativeAtlasData (OutgoingCylinder x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact P037OrientedGeometry.atlas OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn) (outgoingCylinderCharts_cover x d hn)

theorem outgoingCylinderAtlas_dimension : (outgoingCylinderAtlas x d n hn).dimension=4 := rfl

def outgoingCylinderLaws : NativeAtlasLaws (outgoingCylinderAtlas x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact P037OrientedGeometry.laws OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn) (outgoingCylinderCharts_cover x d hn)

def incomingBoundaryAtlas : NativeAtlasData IncomingBoundary := by
  exact P037OrientedGeometry.atlas (𝓡 3) incomingBoundaryChartE3 P037ProductCalibration.incomingBoundaryData incomingBoundaryCharts_cover

theorem incomingBoundaryAtlas_dimension : (incomingBoundaryAtlas).dimension=3 := rfl

def incomingBoundaryLaws : NativeAtlasLaws (incomingBoundaryAtlas) := by
  exact P037OrientedGeometry.laws (𝓡 3) incomingBoundaryChartE3 P037ProductCalibration.incomingBoundaryData incomingBoundaryCharts_cover

def incomingCylinderAtlas : NativeAtlasData IncomingCylinder := by
  exact P037OrientedGeometry.atlas SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover

theorem incomingCylinderAtlas_dimension : (incomingCylinderAtlas).dimension=4 := rfl

def incomingCylinderLaws : NativeAtlasLaws (incomingCylinderAtlas) := by
  exact P037OrientedGeometry.laws SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

def outgoingBoundaryMetric : NativeMetricData (outgoingBoundaryAtlas x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact P037OrientedGeometry.metric 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn) (P037ProductCalibration.outgoingBoundaryData x d n hn) (outgoingBoundaryCharts_cover x d hn)
    (P037CylinderMetric.outgoingBoundary x d n hn S anchor B)

theorem outgoingBoundaryMetric_all_slots (i) (z v w : NativeE 3) :
    (outgoingBoundaryMetric x d n hn S anchor B).tensor i z v w =
      (P037CylinderMetric.outgoingBoundary x d n hn S anchor B).tensor i.1
        ((P037OrientedCharts.signEquiv (m := 3) i.2).symm z)
        ((P037OrientedCharts.signEquiv (m := 3) i.2).symm v)
        ((P037OrientedCharts.signEquiv (m := 3) i.2).symm w) := rfl

def outgoingCylinderMetric : NativeMetricData (outgoingCylinderAtlas x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact P037OrientedGeometry.metric OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn) (outgoingCylinderCharts_cover x d hn)
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B)

theorem outgoingCylinderMetric_all_slots (i) (z v w : NativeE 4) :
    (outgoingCylinderMetric x d n hn S anchor B).tensor i z v w =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor i.1
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm z)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm v)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm w) := rfl

def incomingBoundaryMetric : NativeMetricData (incomingBoundaryAtlas) := by
  exact P037OrientedGeometry.metric (𝓡 3) incomingBoundaryChartE3 P037ProductCalibration.incomingBoundaryData incomingBoundaryCharts_cover
    (P037CylinderMetric.incomingBoundary x d n hn S hS)

theorem incomingBoundaryMetric_all_slots (i) (z v w : NativeE 3) :
    (incomingBoundaryMetric x d n hn S hS).tensor i z v w =
      (P037CylinderMetric.incomingBoundary x d n hn S hS).tensor i.1
        ((P037OrientedCharts.signEquiv (m := 3) i.2).symm z)
        ((P037OrientedCharts.signEquiv (m := 3) i.2).symm v)
        ((P037OrientedCharts.signEquiv (m := 3) i.2).symm w) := rfl

def incomingCylinderMetric : NativeMetricData (incomingCylinderAtlas) := by
  exact P037OrientedGeometry.metric SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover
    (P037CylinderMetric.incomingCylinder x d n hn S hS)

theorem incomingCylinderMetric_all_slots (i) (z v w : NativeE 4) :
    (incomingCylinderMetric x d n hn S hS).tensor i z v w =
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor i.1
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm z)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm v)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm w) := rfl

#print axioms outgoingBoundaryLaws
#print axioms outgoingBoundaryMetric
#print axioms outgoingCylinderLaws
#print axioms outgoingCylinderMetric
#print axioms incomingBoundaryLaws
#print axioms incomingBoundaryMetric
#print axioms incomingCylinderLaws
#print axioms incomingCylinderMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductOriented
