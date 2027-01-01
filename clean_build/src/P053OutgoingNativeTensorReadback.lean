import P053OutgoingFixedTensorFrame

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053OutgoingDeepEnd
open _root_.P053.OutgoingNativeCoordinateChange
open _root_.P053.OutgoingOriginalMetricChange
open _root_.P053.ParallelMetricExtension4D

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

/-- Pointwise tensor readback through the original native and end frames.
The concrete fixed-sheet derivative is substituted only after this
identity has been checked for independent physical parameters. -/
theorem native_tensor_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (ht : 1 < p.2.val)
    (ia : OutgoingChartIndex x d n hn × ℝ)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val))
    (hp : originalNativePoint S i zi = outgoingSourcePoint x d n S p)
    (H : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hH : ∀ v : AdjointModel, HEq ((originalNativeFrameIsometry S i zi).symm (H v))
      (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p.1 p.2
        (initialFrame S hS hAb anchor v)))
    (D : NativeE 4 →L[ℝ] NativeE 4)
    (hD : D = (P053OriginalProductMetric.outgoingChange x d n hn S hS anchor paired.B
      i zi p ht ia z hz hb).toContinuousLinearMap)
    (v : Fin q → NativeE 4) :
    initialFrame S hS hAb anchor (H.symm (a.val i zi.val (fun j => D (v j)))) =
      P053OriginalEndTensor.outgoing x d n S hS hn hAb anchor paired a p ht ia z hz hb v := by
  have hs := P053OriginalEndTensor.outgoing_all_slots x d n S hS hn hAb anchor paired a
    i zi p ht ia z hz hb hp v
  have hc := native_colour_readback x d n hn S hS hAb anchor paired i zi p hp H hH
    (a.val i zi.val (fun j =>
      P053OriginalProductMetric.outgoingChange x d n hn S hS anchor paired.B i zi p ht ia z hz hb (v j)))
  have hd := congrArg (fun D₀ : NativeE 4 →L[ℝ] NativeE 4 =>
    initialFrame S hS hAb anchor (H.symm (a.val i zi.val (fun j => D₀ (v j))))) hD
  exact hd.trans (hs.trans hc).symm

#print axioms native_tensor_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
