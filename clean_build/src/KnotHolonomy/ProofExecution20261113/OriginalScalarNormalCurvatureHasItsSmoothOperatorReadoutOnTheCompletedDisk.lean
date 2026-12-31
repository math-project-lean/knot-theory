import KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature
import KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout
import KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
import Mathlib.Analysis.Normed.Operator.Bilinear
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
open KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature
open KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk

local notation "E" => Model 2
local notation "A1" => (Model 2 →L[ℝ] ℝ)
local notation "A2" => (Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "A" => CompletionScalarNormalReadout.chartConnection
local notation "endMap" => CompletionNativeEndNormalMetric.endSurface

private def operatorCurl (B : E → A1) (y : E) : A2 :=
  fderiv ℝ B y - (fderiv ℝ B y).flip

private theorem operatorCurl_smoothOn {B : E → A1} {U : Set E}
    (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (operatorCurl B) U := by
  let _ : NormedAddCommGroup A1 := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ A1 := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup A2 := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ A2 := ContinuousLinearMap.toNormedSpace
  let F : A2 ≃ₗᵢ[ℝ] A2 := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ B) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hB).2
  have hF0 : ContDiff ℝ ∞ (F : A2 → A2) := F.contDiff
  have hF : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ B y).flip) U := by
    change ContDiffOn ℝ ∞ ((fun v : A2 => F v) ∘ fderiv ℝ B) U
    exact hF0.comp_contDiffOn hD
  exact hD.sub hF

private theorem operatorCurl_smooth {B : E → A1} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (operatorCurl B) := by
  rw [← contDiffOn_univ]
  exact operatorCurl_smoothOn isOpen_univ hB.contDiffOn

private theorem operatorCurl_tsupport (B : E → A1) :
    tsupport (operatorCurl B) ⊆ tsupport B := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  have h : B =ᶠ[𝓝 y] (0 : E → A1) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hD : fderiv ℝ B y = 0 := by
    rw [h.fderiv_eq]
    simp
  apply hy
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [operatorCurl, hD, ContinuousLinearMap.flip_apply, sub_apply, zero_apply, sub_self]

private def chartPullback {K : Representative} (d : ImmersedDisk K) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    (∀ p : Completion.Surface d, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ) →
      Completion.Surface d → E → A2 :=
  fun Ω a y =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let L := (mfderiv 𝓘(ℝ, E) (𝓡 2) (χ d a) y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    (ContinuousLinearMap.precomp ℝ L).comp ((Ω (χ d a y)).comp L)

private theorem actual_end_derivative_through_normal_chart :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool) (q : Circle × Completion.PositiveTime),
    endMap d side q ∈ (χ d a).target →
    ∀ X : TangentSpace Completion.surfaceEndModel q,
      let s := endMap d side q
      let y := (χ d a).symm s
      let J := mfderiv Completion.surfaceEndModel 𝓘(ℝ, E) ((χ d a).symm ∘ endMap d side) q
      @Eq E (mfderiv 𝓘(ℝ, E) (𝓡 2) (χ d a) y (J X))
        (mfderiv Completion.surfaceEndModel (𝓡 2) (endMap d side) q X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro a side q hq X
  let e := χ d a
  let i := endMap d side
  have hes := CompletionOrientedNormalFrame.surfaceChart_spec d a
  have he : e.MDifferentiable 𝓘(ℝ, E) (𝓡 2) :=
    ⟨hes.2.2.1.mdifferentiableOn (by simp), hes.2.2.2.mdifferentiableOn (by simp)⟩
  have hi := (CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffAt
    (x := q) |>.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply q (he.mdifferentiableAt_symm hq) hi X
  have hInv := he.comp_symm_deriv hq
  have hInvX := congrArg (fun L : TangentSpace (𝓡 2) (i q) →L[ℝ] TangentSpace (𝓡 2) (i q) =>
    L (mfderiv Completion.surfaceEndModel (𝓡 2) i q X)) hInv
  let J := mfderiv Completion.surfaceEndModel 𝓘(ℝ, E) (e.symm ∘ i) q
  let W := mfderiv Completion.surfaceEndModel (𝓡 2) i q X
  let L := mfderiv 𝓘(ℝ, E) (𝓡 2) e (e.symm (i q))
  let H := mfderiv (𝓡 2) 𝓘(ℝ, E) e.symm (i q)
  change @Eq E (L (H W)) W at hInvX
  change @Eq E (L (J X)) W
  have hJ : J X = H W := hcomp
  exact (congrArg (fun u => (L u : E)) hJ).trans hInvX

/-- The unique tangent-fiber form is smooth as a full operator in every actual
normal-frame chart. Its compact operator germ uses the original B4441 bump,
and the very same form gives the curvature evaluation in both native ends. -/
theorem the_original_scalar_normal_curvature_has_its_smooth_operator_readout :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃! Ω : ∀ p : Completion.Surface d,
        TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
      (∀ (p : Completion.Surface d) (X : TangentSpace (𝓡 2) p), Ω p X X = 0) ∧
      (∀ a : Completion.Surface d,
        let χa := CompletionOrientedNormalFrame.surfaceChart d a
        let Γ : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ := fun y =>
          let L := (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χa y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
          (ContinuousLinearMap.precomp ℝ L).comp ((Ω (χa y)).comp L)
        ContDiffOn ℝ ∞ Γ χa.source ∧
        (∀ y ∈ χa.source,
          Γ y = fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y -
            (fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y).flip) ∧
        (∀ (x : Model 2) (_hx : x ∈ χa.source), ∃ ψ : ContDiffBump x,
          let P : Model 2 → Model 2 →L[ℝ] ℝ :=
            fun y => ψ y • CompletionScalarNormalReadout.chartConnection d a y
          let D : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
            fun y => fderiv ℝ P y - (fderiv ℝ P y).flip
          let L := Metric.closedBall x ψ.rOut
          L ⊆ χa.source ∧ ContDiff ℝ ∞ D ∧ tsupport D ⊆ L ∧ MemLp D 2 volume ∧
          ∀ y ∈ Metric.ball x ψ.rIn, Γ =ᶠ[𝓝 y] D)) ∧
      (∀ (side : Bool) (q : Circle × Completion.PositiveTime)
        (X Y : TangentSpace Completion.surfaceEndModel q),
        let i := CompletionNativeEndNormalMetric.endSurface d side
        let s := i q
        let χs := CompletionOrientedNormalFrame.surfaceChart d s
        let y := χs.symm s
        let J := mfderiv Completion.surfaceEndModel 𝓘(ℝ, Model 2) (χs.symm ∘ i) q
        let LX := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (J X)
        let LY := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (J Y)
        Ω s
          (mfderiv Completion.surfaceEndModel (𝓡 2) i q X)
          (mfderiv Completion.surfaceEndModel (𝓡 2) i q Y) =
          fderiv ℝ (CompletionScalarNormalReadout.chartConnection d s) y LX LY -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d s) y LY LX) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ω, ⟨hAlt, hEval⟩, hUnique⟩ :=
    the_original_completed_disk_has_its_chart_independent_scalar_normal_curvature d
  have hOperator (a : Completion.Surface d) (y : E) (hy : y ∈ (χ d a).source) :
      chartPullback d Ω a y = operatorCurl (A d a) y := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact hEval a y hy u v
  refine ⟨Ω, ⟨hAlt, ?_, ?_⟩, ?_⟩
  · intro a
    change ContDiffOn ℝ ∞ (chartPullback d Ω a) (χ d a).source ∧
      (∀ y ∈ (χ d a).source, chartPullback d Ω a y = operatorCurl (A d a) y) ∧ _
    have hs := operatorCurl_smoothOn (χ d a).open_source
      (CompletionScalarNormalReadout.chartConnection_smoothOn d a)
    refine ⟨hs.congr (hOperator a), hOperator a, ?_⟩
    intro x hx
    obtain ⟨ψ, hU, hL, hP, hSupp, _, _, hCore, _⟩ :=
      the_original_completed_normal_connection_has_its_actual_compact_chart_curvature d a x hx
    let P : E → A1 := fun y => ψ y • A d a y
    let D := operatorCurl P
    have hSmooth : ContDiff ℝ ∞ D := operatorCurl_smooth hP
    have hDsupport : tsupport D ⊆ Metric.closedBall x ψ.rOut :=
      (operatorCurl_tsupport P).trans hSupp
    have hLcomp : IsCompact (Metric.closedBall x ψ.rOut) := isCompact_closedBall _ _
    have hLp : MemLp D 2 volume := hSmooth.continuous.memLp_of_hasCompactSupport
      (hLcomp.of_isClosed_subset (isClosed_tsupport _) hDsupport)
    refine ⟨ψ, hL, hSmooth, hDsupport, hLp, ?_⟩
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    have hDz : fderiv ℝ P z = fderiv ℝ (A d a) z := ((hCore z hz).1).fderiv_eq (𝕜 := ℝ)
    change chartPullback d Ω a z = operatorCurl P z
    rw [hOperator a z (hU hz)]
    simp only [operatorCurl, hDz]
  · intro side q X Y
    let i := endMap d side
    let s := i q
    let e := χ d s
    let y := e.symm s
    let J := mfderiv Completion.surfaceEndModel 𝓘(ℝ, E) (e.symm ∘ i) q
    let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
    have hs : s ∈ e.target := (CompletionOrientedNormalFrame.surfaceChart_spec d s).2.1
    have hy : y ∈ e.source := e.symm.map_source hs
    have hq : e y = s := e.right_inv hs
    have h := hEval s y hy (N (J X)) (N (J Y))
    change Ω (e y)
      (mfderiv 𝓘(ℝ, E) (𝓡 2) e y (N.symm (N (J X))))
      (mfderiv 𝓘(ℝ, E) (𝓡 2) e y (N.symm (N (J Y)))) =
      fderiv ℝ (A d s) y (N (J X)) (N (J Y)) -
        fderiv ℝ (A d s) y (N (J Y)) (N (J X)) at h
    have hX := actual_end_derivative_through_normal_chart d s side q hs X
    have hY := actual_end_derivative_through_normal_chart d s side q hs Y
    let V := mfderiv Completion.surfaceEndModel (𝓡 2) i q
    let L := mfderiv 𝓘(ℝ, E) (𝓡 2) e y
    change @Eq E (L (J X)) (V X) at hX
    change @Eq E (L (J Y)) (V Y) at hY
    have hRead : Ω (e y) (L (J X)) (L (J Y)) =
        fderiv ℝ (A d s) y (N (J X)) (N (J Y)) -
          fderiv ℝ (A d s) y (N (J Y)) (N (J X)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
    have hAt : Ω (e y) (V X) (V Y) = Ω (e y) (L (J X)) (L (J Y)) :=
      congrArg₂ (fun u v : E => Ω (e y) u v) hX.symm hY.symm
    have hBase : Ω s (V X) (V Y) = Ω (e y) (V X) (V Y) :=
      congrArg (fun p : Completion.Surface d => Ω p (V X) (V Y)) hq.symm
    exact hBase.trans (hAt.trans hRead)
  · intro Ω' hΩ'
    refine hUnique Ω' ⟨hΩ'.1, ?_⟩
    intro a y hy u v
    have h := (hΩ'.2.1 a).2.1 y hy
    exact congrArg (fun B : A2 => B u v) h

end KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk
