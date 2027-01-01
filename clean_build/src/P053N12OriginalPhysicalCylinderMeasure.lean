import P053E29OriginalPhysicalCylinderProjection
import P053N12OriginalCylinderNativeMeasure
import P053N12OriginalPhysicalBoundaryFinite
/-! Exact normalized physical cylinder measures. These are the original
physical boundary measures times the original raw-time Lebesgue measure;
the native pullback/pushforward retains the original degree factor 1/n. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderProjection
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41IncomingMeasure
open Geometry.GG41OutgoingPhysicalMeasure Geometry.GG41CollarMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

namespace Incoming

def measure : Measure (UnitS3×ℝ) :=
  (incomingPhysicalBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)

theorem measure_finite_on_compacts : IsFiniteMeasureOnCompacts (measure x d n hn S hS) := by
  letI := P037ActualBandMeasure.incomingPhysicalBoundary_finite x d n hn S hS
  unfold measure
  infer_instance

theorem measure_pushforward :
    Measure.map (projection n) (P043N01CylinderChannels.Incoming.physicalNativeMeasure x d n hn S hS)=
      measure x d n hn S hS := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  change Measure.map (projection n)
    ((n : ℝ≥0∞)⁻¹ • (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ))=
      ((n : ℝ≥0∞)⁻¹ • Measure.map (incomingNativeSphereMap n)
        (incomingBoundaryMeasure x d S hS hn)).prod (volume : Measure ℝ)
  rw [Measure.map_smul _ (projection_continuous n).measurable.aemeasurable,Measure.prod_smul_left]
  congr 1
  simpa only [projection,Measure.map_id] using
    (Measure.map_prod_map (incomingBoundaryMeasure x d S hS hn) (volume : Measure ℝ)
      (incomingNativeSphereMap n).continuous.measurable measurable_id).symm

end Incoming

namespace Outgoing
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩

def measure : Measure (UnitS3×ℝ) :=
  (outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)

theorem measure_finite_on_compacts : IsFiniteMeasureOnCompacts (measure x d n hn S anchor B) := by
  letI := P037ActualBandMeasure.outgoingPhysicalBoundary_finite x d n hn S anchor B
  unfold measure
  infer_instance

theorem measure_pushforward :
    Measure.map (projection x d n)
      (P043N01CylinderChannels.Outgoing.physicalNativeMeasure x d n hn S anchor B)=
      measure x d n hn S anchor B := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  change Measure.map (projection x d n)
    ((n : ℝ≥0∞)⁻¹ • (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ))=
      ((n : ℝ≥0∞)⁻¹ • Measure.map (GG39bBoundaryDescent.outgoingProjection x d n)
        (sameOutgoingBoundaryMeasure x d n S hn anchor B)).prod (volume : Measure ℝ)
  rw [Measure.map_smul _ (projection_continuous x d n).measurable.aemeasurable,
    Measure.prod_smul_left]
  congr 1
  simpa only [projection,Measure.map_id] using
    (Measure.map_prod_map (sameOutgoingBoundaryMeasure x d n S hn anchor B) (volume : Measure ℝ)
      (GG39bBoundaryDescent.outgoingProjection_continuous x d n).measurable measurable_id).symm

end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderProjection
