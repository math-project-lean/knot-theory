import K036ExplicitApplication
import K036TargetAllOrders
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import CylinderTargetInverse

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

private theorem additive_zero (D : OriginalNativeAnalyticChannel) {Y : Type*}
    [AddCommGroup Y] (f : D.TargetCore → Y) (ha : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := (ha 0 0).symm.trans ((congrArg f (zero_add _)).trans (add_zero _).symm)
  exact add_left_cancel h

private theorem additive_neg (D : OriginalNativeAnalyticChannel) {Y : Type*}
    [AddCommGroup Y] (f : D.TargetCore → Y) (ha : ∀ x y, f (x + y) = f x + f y)
    (x : D.TargetCore) :
    f (-x) = -f x := by
  have h : f (-x) + f x = -f x + f x := by
    calc
      f (-x) + f x = f (-x + x) := (ha (-x) x).symm
      _ = 0 := by k036_done (congrArg f (neg_add_cancel x)).trans (additive_zero D f ha)
      _ = -f x + f x := (neg_add_cancel _).symm
  exact add_right_cancel h

private theorem at_post {A B : Type*} (post : A → B) (P : B → Prop)
    (b : B) (hb : b ∈ range post) (h : ∀ a, P (post a)) : P b :=
  Exists.elim hb (fun a ha => Eq.mp (congrArg P ha) (h a))

private theorem zero_sum {A : Type*} [AddZeroClass A] {z a b : A}
    (hz : z = 0) (ha : a = 0) (hb : b = 0) : z = a + b :=
  hz.trans ((add_zero (0 : A)).symm.trans (congrArg₂ (fun u v => u + v) ha.symm hb.symm))

universe u
section TargetExt
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega₁ : ℝ}
  (S : ASDSetup.Raw.{u} d n omega₁) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

private theorem original_target_ext (a b : Analytic.A07.targetCore S hS R0 Ra)
    (h0 : a.1 = b.1)
    (h2 : alternatingCoreToOrdered Ra R2 a.2.val = alternatingCoreToOrdered Ra R2 b.2.val) :
    a = b := by
  apply Prod.ext h0
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousAlternatingMap.ext
  intro v
  k036_done congrArg (fun t : OriginalCore S 2 R2 => t.val i z v) h2

end TargetExt

end Knot036.Atlas
end
