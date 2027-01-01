import P043RotationOrdinarySmooth

/-! The ordinary branch of the SAME selected D8 metric is the actual
original physical metric pulled back through the literal ordinaryPoint.
A fixed original ambient chart then reads the same tensor through every
true differential slot. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryMetricReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open GG08Reentry1032 P026Ordinary P026OrdinaryCurvature
open KnotHolonomy.P002I02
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
theorem domain_read (z : E4) (hz : z∈D7.native.domain i) :
    z∈ordinarySource x d S D7.charts.beta q a := by
  change z∈(normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at hz
  change z∈(retained809OrdinaryNormalizedChart x d n S D7.charts.beta q a).domain
  simpa only [hi,normalized809Family] using hz

include hi in
theorem metric_physical (z v w : E4) (hz : z∈D7.native.domain i) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    D8.metric.tensor i z v w=
      S.metricData.metric.tensor (ordinaryPoint x d S q a z)
        (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v)
        (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P := ordinary1032Parameter x d n S q a
  let L := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm
  have ho := domain_read x d n S hn D7 i q a hi z hz
  have hsrc : L z∈P.source := ordinary1032_source x d n S q a _ ho.1
  have hLc : ContMDiff (𝓡 4) (𝓡 4) ∞ (L : E4→E4) := L.contDiff.contMDiff
  have hL : MDifferentiableAt (𝓡 4) (𝓡 4) (L : E4→E4) z :=
    hLc.contMDiffAt.mdifferentiableAt (by simp)
  have hd := mfderiv_comp z (P.mdifferentiableAt (by simp) hsrc) hL
  rw [mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv] at hd
  change mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z=
    (mfderiv (𝓡 4) (𝓡 4) P (L z)).comp L.toContinuousLinearMap at hd
  rw [D8.actualTensor]
  simp only [GG08Reentry1034.selected1034Tensor,hi]
  change S.metricData.metric.tensor (P (L z))
    (mfderiv (𝓡 4) (𝓡 4) P (L z) (L v))
    (mfderiv (𝓡 4) (𝓡 4) P (L z) (L w))=_
  rw [hd]
  rfl

/-- True differential of the unchanged ordinary map in an actual fixed
ambient chart, including its original inverse-chart tangent map. -/
theorem tangent_fixed_chart (β : ℝ) (p : Complement S.completion) (z v : E4)
    (hz : z∈ordinarySource x d S β q a) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    originalPreferredChartTangentMap S p (actualCoordinates x d S q a p z)
      (fderiv ℝ (actualCoordinates x d S q a p) z v)=
      mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  let f := actualCoordinates x d S q a p
  have ht : f z∈(extChartAt (𝓡 4) p).target := (extChartAt (𝓡 4) p).map_source hp
  have hi' : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) (extChartAt (𝓡 4) p).symm (f z) :=
    ((contMDiffOn_extChartAt_symm (I:=𝓡 4) (n:=∞) p).contMDiffAt
      ((isOpen_extChartAt_target (I:=𝓡 4) p).mem_nhds ht)).mdifferentiableAt (by simp)
  have hf := (actualCoordinates_contDiffAt x d S β q a p z hz hp).contMDiffAt.mdifferentiableAt (by simp)
  have hP := (ordinaryPoint_contMDiffAt x d S β q a z hz).continuousAt
  have he : ((extChartAt (𝓡 4) p).symm ∘ f)=ᶠ[𝓝 z] ordinaryPoint x d S q a := by
    filter_upwards [hP.eventually ((isOpen_extChartAt_source (I:=𝓡 4) p).mem_nhds hp)] with y hy
    exact (extChartAt (𝓡 4) p).left_inv hy
  have hd := he.mfderiv_eq (I:=𝓘(ℝ,E4)) (I':=𝓡 4)
  rw [mfderiv_comp z hi' hf,mfderiv_eq_fderiv] at hd
  simp only [tangentSpaceCast] at hd
  exact congrArg (fun L : E4→L[ℝ] E4=>L v) hd

include hi in
theorem metric_fixed_chart (p : Complement S.completion) (z v w : E4)
    (hz : z∈D7.native.domain i) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    D8.metric.tensor i z v w=originalPreferredChartTensor S p
      (actualCoordinates x d S q a p z)
      (fderiv ℝ (actualCoordinates x d S q a p) z v)
      (fderiv ℝ (actualCoordinates x d S q a p) z w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  have ho := domain_read x d n S hn D7 i q a hi z hz
  rw [metric_physical x d n S hn D7 gcap D8 i q a hi z v w hz,
    originalPreferredChartTensor_apply,
    tangent_fixed_chart x d n S q a D7.charts.beta p z v ho hp,
    tangent_fixed_chart x d n S q a D7.charts.beta p z w ho hp]
  have he : (extChartAt (𝓡 4) p).symm (actualCoordinates x d S q a p z)=ordinaryPoint x d S q a z :=
    (extChartAt (𝓡 4) p).left_inv hp
  rw [he]

#print axioms metric_physical
#print axioms tangent_fixed_chart
#print axioms metric_fixed_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryMetricReadback
