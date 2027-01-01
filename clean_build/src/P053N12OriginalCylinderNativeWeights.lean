import P053OriginalCapPostedWeight
import P037ProductOriented
import P053N12OriginalSignedCylinderProfile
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
open NativePositiveWeights P037OriginalFlat P037ActualNative
open P037IncomingAuxiliary P043N01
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
local notation "nativeCharts" => P037OrientedGeometry.charts SphereTimeModel
  incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData
local notation "nativeCovers" => P037OrientedGeometry.charts_cover SphereTimeModel
  incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover

/-- Constructed on the exact original incoming cylinder atlas. -/
def weight (gamma delta mu : ℝ) : BaseWeight A :=
  P039ActualPostedWeight.nativeBaseWeight SphereTimeModel nativeCharts nativeCovers
    (fun p => signedCylinderValue gamma delta mu p.2)
    (fun p => signedCylinderValue_positive gamma delta mu p.2)
    ((signedCylinderValue_smooth gamma delta mu).contMDiff.comp contMDiff_snd)

#print axioms weight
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
local notation "nativeCharts" => P037OrientedGeometry.charts OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn)
local notation "nativeCovers" => P037OrientedGeometry.charts_cover OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn)
  (outgoingCylinderCharts_cover x d hn)

def weight (gamma delta mu : ℝ) : BaseWeight A :=
  P039ActualPostedWeight.nativeBaseWeight OutgoingNativeProductModel nativeCharts nativeCovers
    (fun p => signedCylinderValue gamma delta mu p.2)
    (fun p => signedCylinderValue_positive gamma delta mu p.2)
    ((signedCylinderValue_smooth gamma delta mu).contMDiff.comp contMDiff_snd)

#print axioms weight
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CylinderChannels
