import P037ActualOrientedReadout
import P037IncomingAuxiliaryMeasure
import P037OutgoingMeasureClosure

/-! Both ORIGINAL C19 caps, with their actual positive calibrated native
atlases and the prescribed negative/outward orientation dictionaries. The
measure used for the signed native core is exactly 1/n times the original
native measure; its pushforward is the existing normalized physical cap
measure. No native/physical measure or carrier is identified silently. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapMeasure
open P037OriginalFlat P037ActualNative
open P037NativeAtlas P037OrientedGeometry P037IncomingAuxiliary
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17 Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

/-- Same physical native pullback measure, including the original degree. -/
def physicalNativeMeasure : Measure (ActualIncomingNativeCap x d) :=
  (n : ℝ≥0∞)⁻¹ • P037IncomingMeasure.nativeMeasure x d n hn S hS

def physicalNativeMeasure_finite :
    IsFiniteMeasureOnCompacts (physicalNativeMeasure x d n hn S hS) := by
  refine ⟨fun K hK => ?_⟩
  rw [physicalNativeMeasure,Measure.smul_apply]
  exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (by exact_mod_cast hn))
      (P037IncomingMeasure.nativeMeasure_compact_finite x d n hn S anchor B hS K hK)

theorem physicalNativeMeasure_pushforward :
    Measure.map (P037IncomingGeometry.physicalProjection x d n)
      (physicalNativeMeasure x d n hn S hS) =
      P037IncomingMeasure.physicalMeasure x d n hn S hS := by
  simp only [physicalNativeMeasure,P037IncomingMeasure.physicalMeasure,
    normalizedCoverMeasure]
  exact Measure.map_smul _
    (P037IncomingGeometry.physicalProjection_continuous x d n).measurable.aemeasurable


#print axioms physicalNativeMeasure_finite
#print axioms physicalNativeMeasure_pushforward
end Incoming

namespace Outgoing
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩

def physicalNativeMeasure : Measure (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  (n : ℝ≥0∞)⁻¹ • actualGG40NativeSeamMeasure x d n hn S anchor B

def physicalNativeMeasure_finite :
    IsFiniteMeasureOnCompacts (physicalNativeMeasure x d n hn S anchor B) := by
  refine ⟨fun K hK => ?_⟩
  rw [physicalNativeMeasure,Measure.smul_apply]
  exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (by exact_mod_cast hn))
      (actualGG40NativeSeamMeasure_compact_finite x d n hn S anchor B K hK)

theorem physicalNativeMeasure_pushforward :
    Measure.map (outgoingNativeToPhysical x d n hn)
      (physicalNativeMeasure x d n hn S anchor B) =
      actualGG40PhysicalSeamMeasure x d n hn S anchor B := by
  simp only [physicalNativeMeasure,actualGG40PhysicalSeamMeasure,
    normalizedCoverMeasure]
  exact Measure.map_smul _ (outgoingNativeToPhysical_continuous x d n hn).measurable.aemeasurable


#print axioms physicalNativeMeasure_finite
#print axioms physicalNativeMeasure_pushforward
end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapMeasure
