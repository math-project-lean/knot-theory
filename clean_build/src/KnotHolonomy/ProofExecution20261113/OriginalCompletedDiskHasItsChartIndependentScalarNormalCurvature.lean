import KnotHolonomy.ProofExecution20261113.OriginalNormalChartOverlapHasItsActualCompactCurvatureDefect
import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature
import KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature
open KnotHolonomy.ProofExecution20261113.OriginalNormalChartOverlapHasItsActualCompactCurvatureDefect

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature

local notation "E" => Model 2
local notation "A1" => (Model 2 →L[ℝ] ℝ)
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "base" => CompletionNormalQuotientLocalFactory.localBaseSet
local notation "A" => CompletionScalarNormalReadout.chartConnection
local notation "α" => CompletionScalarNormalReadout.scalarConnection

private theorem differentiableAt_derivative {f : E → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (fderiv ℝ f) x := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  obtain ⟨D, ⟨U, hU, hD⟩, hDs⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf2
  have hEq : fderiv ℝ f =ᶠ[𝓝 x] D := by
    filter_upwards [hU] with z hz
    exact (hD z hz).fderiv
  exact (hDs.differentiableAt (by simp)).congr_of_eventuallyEq hEq

/-- Both ordered second-derivative terms are present before antisymmetrizing. -/
private theorem orderedCurl_pullback {B : E → A1} {f : E → E} {x : E}
    (hB : DifferentiableAt ℝ B (f x)) (hf : ContDiffAt ℝ ∞ f x) (u v : E) :
    orderedCurl (fun z => (B (f z)).comp (fderiv ℝ f z)) x u v =
      orderedCurl B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hf' := hf.differentiableAt (by simp)
  have hD := differentiableAt_derivative hf
  have hcomp := hB.comp x hf'
  have hchain : fderiv ℝ (B ∘ f) x =
      (fderiv ℝ B (f x)).comp (fderiv ℝ f x) := fderiv_comp x hB hf'
  have hsym := (hf.isSymmSndFDerivAt (by simp)).eq u v
  change orderedCurl (fun z => ((B ∘ f) z).comp (fderiv ℝ f z)) x u v = _
  rw [orderedCurl, fderiv_clm_comp hcomp hD, hchain]
  change (B (f x) (fderiv ℝ (fderiv ℝ f) x u v) +
      fderiv ℝ B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)) -
    (B (f x) (fderiv ℝ (fderiv ℝ f) x v u) +
      fderiv ℝ B (f x) (fderiv ℝ f x v) (fderiv ℝ f x u)) =
    fderiv ℝ B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) -
      fderiv ℝ B (f x) (fderiv ℝ f x v) (fderiv ℝ f x u)
  rw [hsym]
  ring

private def forward {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (y : E) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    E →L[ℝ] TangentSpace (𝓡 2) (χ d a y) :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  (mfderiv 𝓘(ℝ, E) (𝓡 2) (χ d a) y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

private def backward {K : Representative} (d : ImmersedDisk K)
    (a p : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] E :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((χ d a).symm p)).toContinuousLinearMap.comp
    (mfderiv (𝓡 2) 𝓘(ℝ, E) (χ d a).symm p)

private theorem chartDifferentiable {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    (χ d a).MDifferentiable 𝓘(ℝ, E) (𝓡 2) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  have hs := CompletionOrientedNormalFrame.surfaceChart_spec d a
  exact ⟨hs.2.2.1.mdifferentiableOn (by simp), hs.2.2.2.mdifferentiableOn (by simp)⟩

private theorem backward_forward {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) {y : E} (hy : y ∈ (χ d a).source) (u : E) :
    backward d a (χ d a y) (forward d a y u) = u := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  have h := (chartDifferentiable d a).symm_comp_deriv hy
  have h' := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y =>
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)) h
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  change mfderiv (𝓡 2) 𝓘(ℝ, E) (χ d a).symm (χ d a y)
      (mfderiv 𝓘(ℝ, E) (𝓡 2) (χ d a) y (N.symm u)) = N.symm u at h'
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((χ d a).symm (χ d a y)))
      (mfderiv (𝓡 2) 𝓘(ℝ, E) (χ d a).symm (χ d a y)
        (mfderiv 𝓘(ℝ, E) (𝓡 2) (χ d a) y (N.symm u))) = u
  rw [h', (χ d a).left_inv hy]
  exact N.apply_symm_apply u

private theorem forward_backward {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) {p : Completion.Surface d} (hp : p ∈ (χ d a).target)
    :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    ∀ X : TangentSpace (𝓡 2) p,
      forward d a ((χ d a).symm p) (backward d a p X) = X := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro X
  have h := (chartDifferentiable d a).comp_symm_deriv hp
  have h' := congrArg
    (fun L : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p => L X) h
  let y := (χ d a).symm p
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let W := mfderiv (𝓡 2) 𝓘(ℝ, E) (χ d a).symm p X
  let L := mfderiv 𝓘(ℝ, E) (𝓡 2) (χ d a) y
  change @Eq E (L W) X at h'
  change @Eq E (L (N.symm (N W))) X
  exact (congrArg (fun w => L w) (N.symm_apply_apply W)).trans h'

private def transition {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) : E → E := (χ d b).symm ∘ χ d a

private theorem overlap_target {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) :
    χ d a y ∈ (χ d b).target := by
  rw [(CompletionOrientedNormalFrame.surfaceChart_spec d b).1]
  exact hy.2.2

private theorem transition_smoothAt {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) :
    ContDiffAt ℝ ∞ (transition d a b) y := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  have ha := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.1.contMDiffAt
    ((χ d a).open_source.mem_nhds hy.1)
  have hb := (CompletionOrientedNormalFrame.surfaceChart_spec d b).2.2.2.contMDiffAt
    ((χ d b).open_target.mem_nhds (overlap_target d a b hy))
  exact (hb.comp y ha).contDiffAt

private theorem transition_derivative {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) (u : E) :
    fderiv ℝ (transition d a b) y u = backward d b (χ d a y) (forward d a y u) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  have ha := (chartDifferentiable d a).mdifferentiableAt hy.1
  have hb := (chartDifferentiable d b).mdifferentiableAt_symm (overlap_target d a b hy)
  have h := mfderiv_comp_apply y hb ha
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
  rw [mfderiv_eq_fderiv] at h
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) (transition d a b y)
  let L := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let W := mfderiv (𝓡 2) 𝓘(ℝ, E) (χ d b).symm (χ d a y) (forward d a y u)
  change N.symm (fderiv ℝ (transition d a b) y (L (L.symm u))) = W at h
  rw [L.apply_symm_apply] at h
  change fderiv ℝ (transition d a b) y u = N W
  calc
    _ = N (N.symm (fderiv ℝ (transition d a b) y u)) := (N.apply_symm_apply _).symm
    _ = N W := congrArg (fun w => N w) h

/-- Actual second-frame readout on the first chart; proved from the fixed charts,
not from a compatibility premise supplied by the caller. -/
private theorem actualSecondFrame_eq_pullback {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) :
    actualSecondFrameInFirst d a b y =
      (A d b (transition d a b y)).comp (fderiv ℝ (transition d a b) y) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  have hp := overlap_target d a b hy
  ext u
  rw [ContinuousLinearMap.comp_apply, CompletionScalarNormalReadout.chartConnection_apply,
    transition_derivative d a b hy u]
  change α d b (χ d a y) (forward d a y u) =
    α d b (χ d b ((χ d b).symm (χ d a y)))
      (forward d b ((χ d b).symm (χ d a y))
        (backward d b (χ d a y) (forward d a y u)))
  rw [forward_backward d b hp, (χ d b).right_inv hp]

/-- On the bump's inner ball the old defect theorem gives the equality of
ordinary curls; the genuine coordinate chain rule converts its left side. -/
private theorem overlap_curvature {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) (u v : E) :
    orderedCurl (A d a) y u v =
      orderedCurl (A d b) (transition d a b y)
        (fderiv ℝ (transition d a b) y u) (fderiv ℝ (transition d a b) y v) := by
  obtain ⟨ψ, _, _, _, _, _, _, _, _, _, hCore⟩ :=
    the_original_normal_chart_overlap_has_its_actual_compact_curvature_defect d a b y hy.1
  have hIn : y ∈ Metric.ball y ψ.rIn := Metric.mem_ball_self ψ.rIn_pos
  have hlocal : orderedCurl (actualSecondCut d a b y ψ) y u v =
      orderedCurl (A d a) y u v := hCore.2 y ⟨hy, hIn⟩ u v
  have hψ := ψ.eventuallyEq_one_of_mem_ball hIn
  have hGerm : actualSecondCut d a b y ψ =ᶠ[𝓝 y]
      (fun z => (A d b (transition d a b z)).comp (fderiv ℝ (transition d a b) z)) := by
    filter_upwards [(actualOverlap_isOpen d a b).mem_nhds hy, hψ] with z hz hzψ
    change ψ z • actualSecondFrameInFirst d a b z = _
    have hOne : ψ z = 1 := hzψ
    rw [hOne, one_smul, actualSecondFrame_eq_pullback d a b hz]
  have hBsource : transition d a b y ∈ (χ d b).source :=
    (χ d b).symm.map_source (overlap_target d a b hy)
  have hB : DifferentiableAt ℝ (A d b) (transition d a b y) :=
    ((CompletionScalarNormalReadout.chartConnection_smoothOn d b).contDiffAt
      ((χ d b).open_source.mem_nhds hBsource)).differentiableAt (by simp)
  have h : orderedCurl (actualSecondCut d a b y ψ) y u v =
      orderedCurl (fun z => (A d b (transition d a b z)).comp (fderiv ℝ (transition d a b) z))
        y u v := by
    simp only [orderedCurl, hGerm.fderiv_eq (𝕜 := ℝ)]
  exact hlocal.symm.trans (h.trans (orderedCurl_pullback hB (transition_smoothAt d a b hy) u v))

private def modelCurvature (B : E → A1) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ B y - (fderiv ℝ B y).flip

private def pullbackBilinear {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (L : V →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  let pre : (E →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ L
  pre.comp (B.comp L)

private def chartFiberCurvature {K : Representative} (d : ImmersedDisk K)
    (a p : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ := by
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.surfaceCharts
  dsimp only
  exact pullbackBilinear (V := TangentSpace (𝓡 2) p) (backward d a p)
    (modelCurvature (A d a) ((χ d a).symm p))

private theorem chartFiberCurvature_apply {K : Representative} (d : ImmersedDisk K)
    (a p : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    ∀ X Y : TangentSpace (𝓡 2) p,
      chartFiberCurvature d a p X Y = orderedCurl (A d a) ((χ d a).symm p)
        (backward d a p X) (backward d a p Y) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.surfaceCharts
  dsimp only
  intro X Y
  change pullbackBilinear (V := TangentSpace (𝓡 2) p) (backward d a p)
      (modelCurvature (A d a) ((χ d a).symm p)) X Y = _
  rfl

private theorem chartFiberCurvature_on_intersection {K : Representative} (d : ImmersedDisk K)
    (a b p : Completion.Surface d) (ha : p ∈ (χ d a).target) (hb : p ∈ (χ d b).target)
    :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    ∀ X Y : TangentSpace (𝓡 2) p,
      chartFiberCurvature d a p X Y = chartFiberCurvature d b p X Y := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.surfaceCharts
  dsimp only
  intro X Y
  let y := (χ d a).symm p
  have hy : y ∈ (χ d a).source := (χ d a).symm.map_source ha
  have hq : χ d a y = p := (χ d a).right_inv ha
  have hO : y ∈ actualOverlap d a b := by
    refine ⟨hy, ?_⟩
    change χ d a y ∈ base d a ∩ base d b
    rw [hq, ← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1,
      ← (CompletionOrientedNormalFrame.surfaceChart_spec d b).1]
    exact ⟨ha, hb⟩
  have hTr : transition d a b y = (χ d b).symm p :=
    congrArg (fun q => (χ d b).symm q) hq
  have hD (Z : TangentSpace (𝓡 2) p) :
      fderiv ℝ (transition d a b) y (backward d a p Z) = backward d b p Z := by
    rw [transition_derivative d a b hO]
    change backward d b (χ d a ((χ d a).symm p))
      (forward d a ((χ d a).symm p) (backward d a p Z)) = _
    rw [forward_backward d a ha, hq]
  rw [chartFiberCurvature_apply, chartFiberCurvature_apply]
  change orderedCurl (A d a) y (backward d a p X) (backward d a p Y) = _
  rw [overlap_curvature d a b hO, hTr, hD X, hD Y]

/-- The same literal completed surface carries a unique continuous alternating
bilinear curvature on its tangent fibers, with the actual chart readouts. -/
theorem the_original_completed_disk_has_its_chart_independent_scalar_normal_curvature :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃! Ω : ∀ p : Completion.Surface d,
        TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
      (∀ (p : Completion.Surface d) (X : TangentSpace (𝓡 2) p), Ω p X X = 0) ∧
      (∀ (a : Completion.Surface d) (y : Model 2)
        (_hy : y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source)
        (u v : Model 2),
        let χa := CompletionOrientedNormalFrame.surfaceChart d a
        let L := (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χa y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        Ω (χa y) (L u) (L v) =
          fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y u v -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  let Ω := fun p : Completion.Surface d => chartFiberCurvature d p p
  have hAlt (p : Completion.Surface d) (X : TangentSpace (𝓡 2) p) : Ω p X X = 0 := by
    change chartFiberCurvature d p p X X = 0
    rw [chartFiberCurvature_apply]
    simp only [orderedCurl, sub_self]
  have hEval (a : Completion.Surface d) (y : E) (hy : y ∈ (χ d a).source)
      (u v : E) :
      Ω (χ d a y) (forward d a y u) (forward d a y v) = orderedCurl (A d a) y u v := by
    let p := χ d a y
    have hp : p ∈ (χ d p).target := (CompletionOrientedNormalFrame.surfaceChart_spec d p).2.1
    have ha : p ∈ (χ d a).target := (χ d a).map_source hy
    change chartFiberCurvature d p p (forward d a y u) (forward d a y v) = _
    rw [chartFiberCurvature_on_intersection d p a p hp ha, chartFiberCurvature_apply]
    rw [backward_forward d a hy u, backward_forward d a hy v, (χ d a).left_inv hy]
  refine ⟨Ω, ⟨hAlt, hEval⟩, ?_⟩
  intro Ω' hΩ'
  funext p
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  have hp : p ∈ (χ d p).target := (CompletionOrientedNormalFrame.surfaceChart_spec d p).2.1
  let y := (χ d p).symm p
  have hy : y ∈ (χ d p).source := (χ d p).symm.map_source hp
  have hq : χ d p y = p := (χ d p).right_inv hp
  have h := (hΩ'.2 p y hy (backward d p p X) (backward d p p Y)).trans
    (hEval p y hy (backward d p p X) (backward d p p Y)).symm
  change Ω' (χ d p y)
      (forward d p ((χ d p).symm p) (backward d p p X))
      (forward d p ((χ d p).symm p) (backward d p p Y)) =
    Ω (χ d p y)
      (forward d p ((χ d p).symm p) (backward d p p X))
      (forward d p ((χ d p).symm p) (backward d p p Y)) at h
  rw [forward_backward d p hp X, forward_backward d p hp Y, hq] at h
  exact h

end KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature
