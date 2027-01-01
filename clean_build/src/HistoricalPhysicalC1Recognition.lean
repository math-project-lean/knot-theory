import HistoricalRetainedNormalInverse
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG24 GG01 GG13CoverNative
universe u


open GG13
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)


open GG25Canonical MeasureTheory

open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap
local notation "chart(" p ")" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001


open GP01 KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion

open GG06

theorem retainedOriginalLift_C1_recognition (hn : 0<n) (p : Completion.Surface d.disk)
    (g : P → Model 4) (c : P) (off : ∀ t,g t∈OffAxisSource (G:=S.completion) n (chart(p)))
    (cg : ContinuousAt g c) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,P) (𝓡 4) 1 (fun t=>uniformizingMap S.completion n (chart(p)) (g t)) c →
      ContDiffAt ℝ 1 g c := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hs
  let C := chart(p)
  let N := normalUniformizingCoordinates n
  let e := originalSplitE4
  let t := e.symm (g c)
  have et : e t=g c := e.apply_symm_apply _
  have ne : t.2≠0 := by
    have hh := off c
    rw [GG13.actualOffAxisSource_eq] at hh
    have h := hh.2
    change normalProjection (g c) ≠ 0 at h
    rw [←et] at h
    exact fun hz => h ((join_normproj t).trans hz)
  obtain ⟨f,hf,inv⟩ := retainedNormal_regular_inverse n hn t ne
  have inside (y : P) : N (g y)∈C.chart.source := (off y).1
  have target := C.chart.map_source (inside c)
  have si := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds target)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have ns : ContDiffAt ℝ 1 (fun y => N (g y)) c := by
    apply ContMDiffAt.contDiffAt
    apply (si.comp (f:=fun y=>uniformizingMap S.completion n C (g y)) c hs).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => (C.chart.left_inv (inside y)).symm)
  change ContDiffAt ℝ ∞ f (N (e t)) at hf
  rw [et] at hf
  apply ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp (f:=fun y=>N (g y)) c ns).congr_of_eventuallyEq
  have ce : ContinuousAt (fun y=>e.symm (g y)) c := e.symm.continuous.continuousAt.comp cg
  filter_upwards [ce.tendsto.eventually inv] with y h
  change f (N (e (e.symm (g y)))) = e (e.symm (g y)) at h
  simpa only [Function.comp_apply,e.apply_symm_apply] using h.symm
#print axioms retainedOriginalLift_C1_recognition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
