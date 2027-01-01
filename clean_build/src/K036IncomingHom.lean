import K036ExplicitApplication
import K036HomComponents

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 12288
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037NativeAtlas P039FlatSignedSource
open P037ProductCalibration Geometry.GG41ProductMeasure P037OrientedCharts
open P037Hodge P037BandFields SourceCapBranchedCarrier SourceCapFilledChartedSpace
open P036OriginalTargetDensity P043OriginalProductCores P043NativeChannelCores
open P037IncomingAuxiliary P037IncomingGeometry P037SameWitness
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open NativeTargetJets Knot036.Return

attribute [local instance] originalA07Add

open private additive_zero additive_neg at_post zero_sum original_target_ext from K036AtlasHomAlgebra
universe u
open private transfer_add add_of_components from K036HomComponents


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  (pos : PositiveNormalConvention S) (w : Paired x d n S hn anchor)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (δ : ℝ)

namespace Incoming
-- Resolve the source operations before specializing the channel.
private abbrev sum_statement (D : OriginalNativeAnalyticChannel) (Y : Type*)
    [AddCommGroup Y] (f : D.TargetCore → Y) (s t : D.TargetCore) : Prop :=
  f (s + t) = f s + f t

private abbrev zero_statement (D : OriginalNativeAnalyticChannel) (Y : Type*)
    [AddCommGroup Y] (f : D.TargetCore → Y) : Prop :=
  f 0 = 0

private abbrev neg_statement (D : OriginalNativeAnalyticChannel) (Y : Type*)
    [AddCommGroup Y] (f : D.TargetCore → Y) (s : D.TargetCore) : Prop :=
  f (-s) = -f s

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "Z" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "Back" => fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau
local notation "Ret" => toRetained x d n hn S hS hAb anchor D26 pos w hR tau


theorem fromCylinder_add (s t : (Z).TargetCore) :
    k036_call (@sum_statement (Z) (Analytic.A07.targetCore S hS R0 Ra) (originalA07Add S hS R0 Ra)) [(Back), s, t] := by
  -- After I and C, supply covers, the action and its three laws, X and both
  -- instances, cover data, rank, R, and the four maps/proofs in binder order.
  let lift := transfer_add x d S hS hAb anchor D26
    SphereTimeModel P043IncomingCylinderAtlas.oldCharts
  have rank0 := k036_call (lift)
      [P043IncomingCylinderAtlas.oldCharts_cover,
       (incomingCylinderFiniteDiffeomorph n),
       (P043PhysicalCylinderProjection.Incoming.action_zero n),
       (P043PhysicalCylinderProjection.Incoming.action_add n),
       (P043PhysicalCylinderProjection.Incoming.orbit_type n),
       UnitS3 × ℝ, (inferInstance : TopologicalSpace (UnitS3 × ℝ)),
       (inferInstance : T2Space (UnitS3 × ℝ)), (P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le),
       (0 : ℕ), R0,
       (Ret) R0, P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B (r := 0),
       toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R0,
       P043OriginalIncomingInverseCore.tensor_add x d n S hS hAb anchor hR tau hn w (r := 0)]
  have rank2 := k036_call (lift)
      [P043IncomingCylinderAtlas.oldCharts_cover,
       (incomingCylinderFiniteDiffeomorph n),
       (P043PhysicalCylinderProjection.Incoming.action_zero n),
       (P043PhysicalCylinderProjection.Incoming.action_add n),
       (P043PhysicalCylinderProjection.Incoming.orbit_type n),
       UnitS3 × ℝ, (inferInstance : TopologicalSpace (UnitS3 × ℝ)),
       (inferInstance : T2Space (UnitS3 × ℝ)), (P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le),
       (2 : ℕ), R2,
       (Ret) R2, P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B (r := 2),
       toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R2,
       P043OriginalIncomingInverseCore.tensor_add x d n S hS hAb anchor hR tau hn w (r := 2)]
  k036_bind (add_of_components S hS R0 Ra R2 (Z)) from_slots
    [(Back), (Ret) R0, (Ret) R2,
     scalar_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau,
     two_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau,
     rank0, rank2, s, t]

theorem fromCylinder_zero : k036_call (@zero_statement (Z) (Analytic.A07.targetCore S hS R0 Ra) (originalA07Add S hS R0 Ra)) [(Back)] :=
  by
    k036_bind (@additive_zero (Z) (Analytic.A07.targetCore S hS R0 Ra) (originalA07Add S hS R0 Ra)) from_slots
      [(Back), fromCylinder_add x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau]

theorem fromCylinder_neg (s : (Z).TargetCore) : k036_call (@neg_statement (Z) (Analytic.A07.targetCore S hS R0 Ra) (originalA07Add S hS R0 Ra)) [(Back), s] :=
  by
    k036_bind (@additive_neg (Z) (Analytic.A07.targetCore S hS R0 Ra) (originalA07Add S hS R0 Ra)) from_slots
      [(Back), fromCylinder_add x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau, s]

#print axioms fromCylinder_add
#print axioms fromCylinder_zero
#print axioms fromCylinder_neg

end Incoming

end Knot036.Atlas
end
