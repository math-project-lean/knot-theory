import P053OutgoingProductRegularTensor
import P053CrossAtlasLeviCivita
import P053RetainedConnection

/-! Actual outgoing product-to-original ordinary chart metric and
Levi-Civita laws. These charts cover regular end points outside the root
tubes as well as those inside them. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace P053.OutgoingOrdinaryConnectionChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037ActualNative GC03 GC04
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open P053OutgoingRegularTensor
open P053OutgoingDeepEnd
open OriginalRegularTensorPullback

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)

local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def localDomain (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) : Set (NativeE 4) :=
  domain x d n hn R cap a₀ y₀ ia ∩ (sourcePoint x d n hn R cap a₀ y₀ S ia) ⁻¹'
    ((chartAt (NativeE 4) b).source ∩ originalRegularFrameBase S b)

theorem localDomain_open (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) :
    IsOpen (localDomain x d n hn S R cap a₀ y₀ ia b) :=
  (sourcePoint_smooth x d n hn R cap a₀ y₀ S ia).continuousOn.isOpen_inter_preimage (domain_open x d n hn R cap a₀ y₀ ia)
    ((chartAt (NativeE 4) b).open_source.inter (originalRegularFrameBase_open S b))

def coordinateChange (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) :
    NativeE 4 → NativeE 4 := coordinates S b (sourcePoint x d n hn R cap a₀ y₀ S ia)

theorem coordinateChange_mem (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b) :
    coordinateChange x d n hn S R cap a₀ y₀ ia b z ∈ originalRegularDomain S b :=
  coordinates_mem S b (sourcePoint x d n hn R cap a₀ y₀ S ia) z hz.2.1 hz.2.2

theorem coordinateChange_smooth (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion) :
    ContDiffOn ℝ ∞ (coordinateChange x d n hn S R cap a₀ y₀ ia b) (localDomain x d n hn S R cap a₀ y₀ ia b) := by
  intro z hz
  exact (coordinates_smoothAt S b (sourcePoint x d n hn R cap a₀ y₀ S ia) z
    ((sourcePoint_smooth x d n hn R cap a₀ y₀ S ia).contMDiffAt ((domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz.1))
    hz.2.1).contDiffWithinAt

include hS in
theorem metric (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b) (v w : NativeE 4) :
    originalNativeMetricTensor S (.inr b) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
      (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z v)
      (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z w) =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor ia z v w := by
  have h := coordinates_metric S hS b (sourcePoint x d n hn R cap a₀ y₀ S ia) z
    ((sourcePoint_smooth x d n hn R cap a₀ y₀ S ia).contMDiffAt ((domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz.1))
    hz.2.1 hz.2.2 v w
  change originalNativeMetricTensor S (.inr b) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
    (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z v)
    (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z w) =
      S.metricData.metric.tensor (sourcePoint x d n hn R cap a₀ y₀ S ia z)
        (mfderiv 𝓘(ℝ,NativeE 4) (𝓡 4) (sourcePoint x d n hn R cap a₀ y₀ S ia) z v)
        (mfderiv 𝓘(ℝ,NativeE 4) (𝓡 4) (sourcePoint x d n hn R cap a₀ y₀ S ia) z w) at h
  rw [sourcePoint_derivative x d n hn R cap a₀ y₀ S ia z hz.1 v,
    sourcePoint_derivative x d n hn R cap a₀ y₀ S ia z hz.1 w] at h
  exact h.trans (outgoingChartTangent_metric x d n hn S hS anchor B
    (_root_.P053.OutgoingOriginalMetricChange.regularParameter x d n hn R cap a₀ y₀ ia z)
    (parameter_time x d n hn R cap a₀ y₀ ia z hz.1) ia z (parameter_readback x d n hn R cap a₀ y₀ ia z hz.1) v w).symm

def metricOverlap (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b) :
    MetricOverlapAt
      (P026LC.coordinateMetric (outgoingCylinderNativeAtlas x d n hn)
        (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia)
      (P026LC.coordinateMetric (originalNativeAtlas S) (originalNativeMetric S hS) (.inr b))
      (P053CrossAtlasLC.coordinateChange (coordinateChange x d n hn S R cap a₀ y₀ ia b))
      (P053CrossAtlasLC.coordinates 4 z) := by
  let F := coordinateChange x d n hn S R cap a₀ y₀ ia b
  let U := localDomain x d n hn S R cap a₀ y₀ ia b
  let g := P037CylinderMetric.outgoingCylinder x d n hn S anchor B
  let e := P053CrossAtlasLC.coordinates 4
  have hU : IsOpen U := localDomain_open x d n hn S R cap a₀ y₀ ia b
  have hF : ContDiffOn ℝ ∞ F U := coordinateChange_smooth x d n hn S R cap a₀ y₀ ia b
  have hs : U ⊆ (outgoingCylinderNativeAtlas x d n hn).domain ia := fun _ h => h.1.1
  have ht : MapsTo F U ((originalNativeAtlas S).domain (.inr b)) :=
    fun y hy => coordinateChange_mem x d n hn S R cap a₀ y₀ ia b y hy
  have hz' : e.symm (e z) ∈ U := by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hfz : e.symm (P053CrossAtlasLC.coordinateChange F (e z)) ∈
      (originalNativeAtlas S).domain (.inr b) := by
    change e.symm (e (F (e.symm (e z)))) ∈ _
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht hz
  refine {
    smooth := P053CrossAtlasLC.coordinateChange_smoothAt U hU F hF _ hz'
    source_entries := ?_
    target_entries := ?_
    source_det := ?_
    target_det := ?_
    target_symmetric := ?_
    pull := ?_ }
  · intro j k
    exact (P026LC.coordinateMetric_smoothAt (outgoingCylinderNativeAtlas x d n hn) g ia _
      (hs hz') j k).differentiableAt (by simp)
  · intro j k
    exact (P026LC.coordinateMetric_smoothAt (originalNativeAtlas S) (originalNativeMetric S hS)
      (.inr b) _ hfz j k).differentiableAt (by simp)
  · exact (P026LC.coordinateMetric_posDef (outgoingCylinderNativeAtlas x d n hn) g ia _ (hs hz')).det_pos.ne'
  · exact (P026LC.coordinateMetric_posDef (originalNativeAtlas S) (originalNativeMetric S hS)
      (.inr b) _ hfz).det_pos.ne'
  · have hnb := e.symm.continuousAt.preimage_mem_nhds
      (((originalNativeAtlas S).domain_open (.inr b)).mem_nhds hfz)
    filter_upwards [hnb] with q hq
    exact P026LC.coordinateMetric_symmetric (originalNativeAtlas S)
      (originalNativeMetric S hS) (.inr b) q hq
  · have hnb := e.symm.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hnb] with q hq
    apply (P026LC.tensorMatrix_covariant _ _ _ ?_).symm
    intro v w
    change originalNativeMetricTensor S (.inr b)
      (e.symm (P053CrossAtlasLC.coordinateChange F q))
      (e.symm (fderiv ℝ (P053CrossAtlasLC.coordinateChange F) q v))
      (e.symm (fderiv ℝ (P053CrossAtlasLC.coordinateChange F) q w)) =
      g.tensor ia (e.symm q) (e.symm v) (e.symm w)
    rw [P053CrossAtlasLC.coordinateChange_fderiv U hU F hF q hq]
    simpa only [e,F,g,P053CrossAtlasLC.coordinateChange,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      metric x d n hn S hS anchor B R cap a₀ y₀ ia b (e.symm q) hq (e.symm v) (e.symm w)

theorem christoffel (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b) (v w : NativeE 4) :
    fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z
      (P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
        (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia z v w) =
      fderiv ℝ (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b)) z v w +
        (show NativeE 4 from (originalNativeConnection S hS).christoffel (.inr b) (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
          (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z v)
          (fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z w)) := by
  let F := coordinateChange x d n hn S R cap a₀ y₀ ia b
  have ht := coordinateChange_mem x d n hn S R cap a₀ y₀ ia b z hz
  have h := P053CrossAtlasLC.two_metric_connection_change (localDomain x d n hn S R cap a₀ y₀ ia b)
    (localDomain_open x d n hn S R cap a₀ y₀ ia b) F (coordinateChange_smooth x d n hn S R cap a₀ y₀ ia b)
    (P026LC.coordinateMetric (outgoingCylinderNativeAtlas x d n hn)
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia)
    (P026LC.coordinateMetric (originalNativeAtlas S) (originalNativeMetric S hS) (.inr b))
    z hz (metricOverlap x d n hn S hS anchor B R cap a₀ y₀ ia b z hz) v w
  change fderiv ℝ F z (P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia z v w) =
      fderiv ℝ (fderiv ℝ F) z v w +
        (show NativeE 4 from P026LC.nativeLC (originalNativeAtlas S) (originalNativeMetric S hS) (.inr b) (F z)
          (fderiv ℝ F z v) (fderiv ℝ F z w)) at h
  rw [RetainedConnection.nativeLC_eq_original (originalNativeAtlas S)
    (originalNativeMetric S hS) (.inr b) (F z) ht] at h
  exact h

#print axioms coordinateChange_smooth
#print axioms metric
#print axioms metricOverlap
#print axioms christoffel
end P053.OutgoingOrdinaryConnectionChange
