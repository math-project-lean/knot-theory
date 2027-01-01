import P053OutgoingNativeTensorReadback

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

local instance orderedSMul (q : ℕ) : SMul ℝ (NativeOrdered 4 q AdjointModel) := inferInstance

theorem outgoing_add_apply {q : ℕ} (a b : _root_.P053.OriginalPhysicalTensor.Core S q)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (ht : 1 < p.2.val)
    (ia : OutgoingChartIndex x d n hn × ℝ)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val))
    (v : Fin q → NativeE 4) :
    P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired (a+b) p ht ia z hz hb v =
      P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a p ht ia z hz hb v +
      P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired b p ht ia z hz hb v := by
  let T := outgoingChartTangentEquiv x d n hn S hS anchor paired.B p ht ia z hz hb
  let C := P053OriginalEndTensor.outgoingColour x d n S hS hn hAb anchor paired p
  let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q (outgoingSourcePoint x d n S p)
  have hab := P053OriginalEndTensor.outgoing_apply (q := q) x d n S hS hn hAb anchor paired (a+b) p ht ia z hz hb v
  have ha := P053OriginalEndTensor.outgoing_apply (q := q) x d n S hS hn hAb anchor paired a p ht ia z hz hb v
  have hb' := P053OriginalEndTensor.outgoing_apply (q := q) x d n S hS hn hAb anchor paired b p ht ia z hz hb v
  have he := congrArg (fun t : NativeOrdered 4 q AdjointModel => C (t (fun j => T (v j)))) (V.map_add a b)
  exact hab.trans (he.trans ((C.map_add _ _).trans
    (congrArg₂ (fun u w => u+w) ha.symm hb'.symm)))

theorem outgoing_smul_apply {q : ℕ} (r : ℝ) (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (ht : 1 < p.2.val)
    (ia : OutgoingChartIndex x d n hn × ℝ)
    (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val))
    (v : Fin q → NativeE 4) :
    P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired (r • a) p ht ia z hz hb v =
      r • P053OriginalEndTensor.outgoing (q := q) x d n S hS hn hAb anchor paired a p ht ia z hz hb v := by
  let T := outgoingChartTangentEquiv x d n hn S hS anchor paired.B p ht ia z hz hb
  let C := P053OriginalEndTensor.outgoingColour x d n S hS hn hAb anchor paired p
  let V := _root_.P053.OriginalPhysicalTensor.valueLinear S hS q (outgoingSourcePoint x d n S p)
  have hra := P053OriginalEndTensor.outgoing_apply (q := q) x d n S hS hn hAb anchor paired (r • a) p ht ia z hz hb v
  have ha := P053OriginalEndTensor.outgoing_apply (q := q) x d n S hS hn hAb anchor paired a p ht ia z hz hb v
  have he := congrArg (fun t : NativeOrdered 4 q AdjointModel => C (t (fun j => T (v j)))) (V.map_smul r a)
  exact hra.trans (he.trans ((C.map_smul r _).trans (congrArg (fun u => r • u) ha.symm)))

#print axioms outgoing_add_apply
#print axioms outgoing_smul_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
