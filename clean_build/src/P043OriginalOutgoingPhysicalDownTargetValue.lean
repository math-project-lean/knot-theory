import P043OriginalOutgoingPhysicalTargetValue

set_option maxErrors 1

/-! Ordinary equality for the exact original outgoing physical map and the
existing downTarget value. No new map, source space or hypothesis is defined. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative P037Hodge P037BandFields
open P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
universe u

-- Reuse the actual qualified original local instances; introduce no new instance.
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.instT2SpaceOutgoingBoundary_p043OriginalOutgoingPhysicalForward
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.instChartedSpaceBoundaryCoordOutgoingBoundary_p043OriginalOutgoingPhysicalForward


p043_outgoing_physical_value_observe "outgoing_downTarget_value_theorem"
theorem targetLinear_downTarget_value :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
    (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
    (D26 : GG26Data x d S hS hAb anchor)
      (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
      (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
      (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
      (delta mu : ℝ)
      (s : OriginalCore S 0 R0×SelfDualCore S hS Ra),
      targetLinear x d n S hS hAb hPositive anchor hn w D26 Ra R2 R0 delta mu s =
      P043CoreCapCylinderRefinementTarget.downTarget
        x d S hS hAb anchor D26 OutgoingNativeProductModel
        (P043OutgoingCylinderAtlas.oldCharts x d n hn)
        (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn)
        (outgoingCylinderFiniteDiffeomorph x d n hn)
        (P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn)
        (P043PhysicalCylinderProjection.Outgoing.action_add x d n hn)
        (P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn)
        (P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B)
        (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B)
        (P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor w.B)
        (fun _ _=>rfl)
        (P043OriginalOutgoingCylinderTarget.targetLinear
          x d n S hS hAb hPositive anchor hn w Ra R2 R0 s)
        (P043OriginalOutgoingCylinderTarget.target_scalar_signed
          x d n S hS hAb hPositive anchor hn w Ra R2 R0 D26 s)
        (P043OriginalOutgoingCylinderTarget.target_two_signed
          x d n S hS hAb hPositive anchor hn w Ra R2 R0 D26 s) := by
  intro x d n inst S hS hAb pos anchor hn w D26 Ra R2 R0 delta mu s
  have hValue := P043OriginalOutgoingPhysicalForward.targetLinear_value
    x d n S hS hAb pos anchor hn w D26 Ra R2 R0 delta mu s
  have hDescend := P043CoreCapCylinderRefinementTargetMonoid.descendLinear_apply
    x d S hS hAb anchor D26 OutgoingNativeProductModel
    (P043OutgoingCylinderAtlas.oldCharts x d n hn)
    (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.action_add x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn)
    (P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B)
    (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B)
    (P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor w.B)
    (fun _ _=>rfl)
    (P043OriginalOutgoingCylinderTarget.targetLinear x d n S hS hAb pos anchor hn w Ra R2 R0)
    (P043OriginalOutgoingCylinderTarget.target_scalar_signed x d n S hS hAb pos anchor hn w Ra R2 R0 D26)
    (P043OriginalOutgoingCylinderTarget.target_two_signed x d n S hS hAb pos anchor hn w Ra R2 R0 D26) s
  have hforward := hValue.trans hDescend
  exact hforward

#print axioms targetLinear_downTarget_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward
