import P053RefinedHodgeDescent
import P053ProductNativePackets
import P053AuxiliaryHodgeData

/-! The original incoming and outgoing cylinder Hodge is recovered from
its positive refinement on the entire native chart, with both tangent
slots and the original orientation sign retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 160000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductUnrefineHodge
open P037NativeAtlas P037OriginalFlat P037OrientedGeometry P037ProductOriented P037ActualNative
open P053RefinedCore
open Geometry Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)

/-- Incoming positive-core self-duality implies the original raw Hodge identity. -/
theorem incoming_unrefine_selfDual
    (s : AtlasCore x d S hS hAb anchor SphereTimeModel
      (charts SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData)
      (charts_cover SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData
        incomingCylinderCharts_cover) 2)
    (hs : ∀ i z, z ∈ P037ProductOriented.incomingCylinderAtlas.domain i →
      (P053ProductNativePackets.incomingHodge x d n hn S hS hAb anchor).star i z
        (s.val i z) = s.val i z)
    (i : IncomingChartIndex × ℝ) (z : NativeE 4)
    (hz : z ∈ (incomingCylinderChartE4 i).target) :
    (P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder).star i z
      ((unrefineLinear x d S hS hAb anchor SphereTimeModel incomingCylinderChartE4
        incomingCylinderCharts_cover P037ProductCalibration.incomingCylinderData 2 s).val i z) =
      (unrefineLinear x d S hS hAb anchor SphereTimeModel incomingCylinderChartE4
        incomingCylinderCharts_cover P037ProductCalibration.incomingCylinderData 2 s).val i z := by
  rw [P053E29Cap.originalHodgeTwo_readback]
  exact P053RefinedHodgeDescent.unrefine_selfDual x d S hS hAb anchor SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover P037ProductCalibration.incomingCylinderData
    P037ProductCalibration.incomingCylinderSign (fun _ _ => rfl)
    (P037CylinderMetric.incomingCylinder x d n hn S hS) s hs i z hz

section Outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

/-- Outgoing positive-core self-duality implies the same original raw Hodge identity. -/
theorem outgoing_unrefine_selfDual
    (s : AtlasCore x d S hS hAb anchor OutgoingNativeProductModel
      (charts OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
        (P037ProductCalibration.outgoingCylinderData x d n hn))
      (charts_cover OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
        (P037ProductCalibration.outgoingCylinderData x d n hn)
        (outgoingCylinderCharts_cover x d hn)) 2)
    (hs : ∀ i z, z ∈ (P037ProductOriented.outgoingCylinderAtlas x d n hn).domain i →
      (P053ProductNativePackets.outgoingHodge x d n hn S hS hAb anchor G).star i z
        (s.val i z) = s.val i z)
    (i : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn i).target) :
    (P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder).star i z
      ((unrefineLinear x d S hS hAb anchor OutgoingNativeProductModel
        (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
        (P037ProductCalibration.outgoingCylinderData x d n hn) 2 s).val i z) =
      (unrefineLinear x d S hS hAb anchor OutgoingNativeProductModel
        (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
        (P037ProductCalibration.outgoingCylinderData x d n hn) 2 s).val i z := by
  refine (P053E29Cap.originalHodgeTwo_readback x d S hS hAb anchor hn G
    .outgoingCylinder i z _).trans ?_
  exact P053RefinedHodgeDescent.unrefine_selfDual x d S hS hAb anchor OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn)
    (P037ProductCalibration.outgoingCylinderSign x d n hn) (fun _ _ => rfl)
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) s hs i z hz
end Outgoing

#print axioms incoming_unrefine_selfDual
#print axioms outgoing_unrefine_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductUnrefineHodge
end
