import P053OriginalPhysicalTensor
import P053OriginalEndColourReadback

/-! Read the same original compact-core tensor in the actual original
product-end tangent and colour frames.  Every tensor slot is transported.
The base point equality refers to the original physical maps; the native
tensor is not replaced by a freely chosen product section. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P026Ordinary P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P037ActualNative
open KnotHolonomy.P002I02 NativeFiniteJets P053OriginalDeepEnd P053OriginalProductMetric
universe u
variable (x : TargetSpectralPoint)
variable (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
variable (hS : S.GeometryConditions) (hn : 0 < n)
variable (hAb : AbelianBoundary S) (anchor : Circle) [NeZero n]
variable (w : Paired x d n S hn anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)


def incoming {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (p : Complement unknotRepresentative × Completion.PositiveTime) (ht : 1 < p.2.val)
    (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z = (p.1.val,p.2.val)) :
    NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (incomingColour x d n S hS hn hAb anchor w hR p).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((_root_.P053.OriginalPhysicalTensor.value S hS a (incomingSourcePoint x d n S p)).compContinuousLinearMap
      (fun _ => (incomingChartTangentEquiv x d n hn S hS p ht ia z hz hb).toContinuousLinearMap))


def outgoing {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (ht : 1 < p.2.val)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val)) :
    NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (outgoingColour x d n S hS hn hAb anchor w p).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((_root_.P053.OriginalPhysicalTensor.value S hS a (outgoingSourcePoint x d n S p)).compContinuousLinearMap
      (fun _ => (outgoingChartTangentEquiv x d n hn S hS anchor w.B p ht ia z hz hb).toContinuousLinearMap))



#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndTensor
