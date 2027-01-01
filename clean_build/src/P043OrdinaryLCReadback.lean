import P043OrdinaryMetricReadback
import P043EuclideanMetricPullback
import P053E29RawOriginalJetConnection

/-! The actual selected ordinary LC is the original physical LC in a
fixed ambient chart, transformed by the TRUE first and second derivatives
of ordinaryPoint's chart coordinates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryLCReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open P026Ordinary P026OrdinaryCurvature P026LC
open KnotHolonomy.P002I02 P043OrdinaryMetricReadback P043EuclideanMetricPullback
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (gcap : ∀ _z : CapFilledCarrier x d n, E4→L[ℝ] E4→L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7)
  (i : D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (hi : D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))

include hi in
theorem lc_fixed_chart (p : Complement S.completion) (z v w : E4)
    (hz : z∈D7.native.domain i)
    (hreg : actualCoordinates x d S q a p z∈originalRegularDomain S p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    fderiv ℝ (actualCoordinates x d S q a p) z (nativeLC D7.native D8.metric i z v w)=
      @HAdd.hAdd E4 E4 E4 inferInstance
      (fderiv ℝ (fderiv ℝ (actualCoordinates x d S q a p)) z v w)
      ((originalNativeConnection S hS).christoffel (.inr p)
        (actualCoordinates x d S q a p z)
        (fderiv ℝ (actualCoordinates x d S q a p) z v)
        (fderiv ℝ (actualCoordinates x d S q a p) z w) : E4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  let f := actualCoordinates x d S q a p
  have ho := domain_read x d n S hn D7 i q a hi z hz
  have hf := actualCoordinates_contDiffAt x d S D7.charts.beta q a p z ho hp
  have hg := (D8.metric.smooth i).contDiffAt ((D7.native.domain_open i).mem_nhds hz)
  have hh := (originalPreferredChartTensor_smooth_regular S p).contDiffAt
    ((originalRegularDomain_open S p).mem_nhds hreg)
  have hP := (ordinaryPoint_contMDiffAt x d S D7.charts.beta q a z ho).continuousAt
  have hnear := hP.eventually ((isOpen_extChartAt_source (I:=𝓡 4) p).mem_nhds hp)
  have hpull : ∀ᶠ y in 𝓝 z, ∀ u v,
      originalPreferredChartTensor S p (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)=
        D8.metric.tensor i y u v := by
    filter_upwards [(D7.native.domain_open i).mem_nhds hz,hnear] with y hy hpy
    intro u v
    exact (metric_fixed_chart x d n S hn D7 gcap D8 i q a hi p y u v hy hpy).symm
  have h := coefficient_pullback (D8.metric.tensor i) (originalPreferredChartTensor S p)
    f z hf hg hh (D8.metric.symmetric i z hz) (D8.metric.positive i z hz)
    (Filter.Eventually.of_forall (fun y=>originalPreferredChartTensor_symmetric S p y))
    (originalPreferredChartTensor_positive_regular S p (f z) hreg) hpull v w
  rw [coefficient_native D7.native D8.metric i] at h
  have he : coefficient (originalPreferredChartTensor S p) (f z)=
      (originalNativeConnection S hS).christoffel (.inr p) (f z) := by
    change coefficient ((originalNativeMetric S hS).tensor (.inr p)) (f z)=_
    rw [coefficient_native (originalNativeAtlas S) (originalNativeMetric S hS) (.inr p)]
    exact P043NativeMetricConnectionIdentity.nativeLC_eq_metricChristoffel
      (originalNativeAtlas S) (originalNativeMetric S hS) (.inr p) (f z) hreg
  rw [he] at h
  exact h

#print axioms lc_fixed_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryLCReadback
