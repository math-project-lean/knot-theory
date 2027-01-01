import P043OriginalIncomingCylinderTensor
import P037IncomingSourceCylinder

/-! The complete incoming end uses the original physical fibre isometry
at its actual clock and the unchanged P012 reference gauge.  This gives
the genuine scalar/one/SD2 transport at every time greater than one. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open Geometry.GG26CanonicalFibre Geometry.P012IncomingFrame
open P037OriginalFlat P037OriginalProduct P037ActualNative P037Matching P037ProductCalibration
open P037BandCoordinates P037BandFields Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P043OriginalIncomingCylinderTensor
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def gaugeInverse (r : IncomingPuncturedCollarParameters x d) : AdjointModel≃ₗᵢ[ℝ]AdjointModel :=
  (actualEndAdjointFrame S.bundle false (incomingWholePuncturedRetainedPosting x d n S.completion r)
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion r)).symm.trans
      (frame x d S hS anchor hR hAb r).symm

theorem gaugeInverse_read (r : IncomingPuncturedCollarParameters x d) (A : AdjointModel) :
    gaugeInverse x d n S hS hAb anchor hR r A=inverseOperator x d S hS anchor hR hAb r A := by
  change (frame x d S hS anchor hR hAb r).symm
    ((actualEndAdjointFrame S.bundle false (incomingWholePuncturedRetainedPosting x d n S.completion r)
      (incomingWholePuncturedRetainedPosting_mem x d n S.completion r)).symm A)=_
  rw [inverse_readback,LinearIsometryEquiv.apply_symm_apply]

variable (tau : capAttachmentTimeOpen x d)

def fibre (p : active) : Fiber S.bundle (point x d n S p)≃ₗᵢ[ℝ]V0 :=
  (actualOriginalFrame S.bundle (point x d n S p)).symm.trans
    ((actualGlobalToEndFrame S.bundle false (point x d n S p)).trans
      ((gaugeInverse x d n S hS hAb anchor hR (reference x d tau p)).trans
        (initialFrame S hS hAb anchor)))

theorem fibre_read (p : active) (A : Fiber S.bundle (point x d n S p)) :
    fibre x d n S hS hAb anchor hR tau p A=
      inverseColour x d n S hS hAb anchor hR tau p
        ((actualOriginalFrame S.bundle (point x d n S p)).symm A) := by
  change initialFrame S hS hAb anchor
    (gaugeInverse x d n S hS hAb anchor hR (reference x d tau p)
      (actualGlobalToEndFrame S.bundle false (point x d n S p)
        ((actualOriginalFrame S.bundle (point x d n S p)).symm A)))=_
  rw [gaugeInverse_read]
  rfl

variable (hn : 0<n)

/-- The unchanged SOURCE hodgeAt is transported by the proved original
metric and orientation identities, with the actual two tangent slots. -/
def sourceToCylinder (p : active) (ht : 1<p.val.2)
    (ia : IncomingChartIndex×ℝ) (z : E4) (hz : z∈(incomingCylinderChartE4 ia).target)
    (hb : (incomingCylinderChartE4 ia).symm z=p.val) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let T := incomingChartTangentEquiv x d n hn S hS (parameter p) ht ia z hz hb
  let J := fibre x d n S hS hAb anchor hR tau p
  exact originalCalibratedScalarOneSD S.completion S.metricData.metric
    (point x d n S p) nativeBasis T J
    ((P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z)
    (P037ProductCalibration.incomingCylinderSign ia z)
    (incomingChartTangent_metric x d n hn S hS (parameter p) ht ia z hb)
    (incomingChartTangent_orientation x d n S (parameter p) ia z hz hb)

#print axioms fibre_read
#print axioms sourceToCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalFibre
