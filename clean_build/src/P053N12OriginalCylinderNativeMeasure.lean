import P037ProductOriented
import P053E29OriginalFlatSignedFoundation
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
open NativePositiveWeights P037OriginalFlat P037ActualNative P039FlatSignedSource
open P037IncomingAuxiliary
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

def nativeMeasure : Measure IncomingCylinder := incomingCylinderMeasure x d S hS hn

def physicalNativeMeasure : Measure IncomingCylinder := (n : ℝ≥0∞)⁻¹ • nativeMeasure x d n hn S hS

theorem physicalNativeMeasure_finite :
    IsFiniteMeasureOnCompacts (physicalNativeMeasure x d n hn S hS) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  haveI : IsFiniteMeasureOnCompacts (nativeMeasure x d n hn S hS) := by
    unfold nativeMeasure incomingCylinderMeasure
    infer_instance
  refine ⟨fun K hK => ?_⟩
  rw [physicalNativeMeasure,Measure.smul_apply]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast hn)) hK.measure_lt_top

end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def nativeMeasure : Measure (OutgoingCylinder x d n) :=
  (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)

def physicalNativeMeasure : Measure (OutgoingCylinder x d n) :=
  (n : ℝ≥0∞)⁻¹ • nativeMeasure x d n hn S anchor B

theorem physicalNativeMeasure_finite :
    IsFiniteMeasureOnCompacts (physicalNativeMeasure x d n hn S anchor B) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  haveI : IsFiniteMeasureOnCompacts (nativeMeasure x d n hn S anchor B) := by
    unfold nativeMeasure
    infer_instance
  refine ⟨fun K hK => ?_⟩
  rw [physicalNativeMeasure,Measure.smul_apply]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast hn)) hK.measure_lt_top

end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CylinderChannels
