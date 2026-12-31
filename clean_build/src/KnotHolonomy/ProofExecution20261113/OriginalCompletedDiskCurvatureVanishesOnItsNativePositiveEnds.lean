import KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsNativePositiveEndFlatness
import KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold Topology
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsNativePositiveEndFlatness
open KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsChartIndependentScalarNormalCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskCurvatureVanishesOnItsNativePositiveEnds

local notation "E" => Model 2
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "iEnd" => CompletionNativeEndNormalMetric.endSurface
local notation "A" => CompletionScalarNormalReadout.chartConnection

private theorem normalChart_differentiable {K : Representative}
    (d : ImmersedDisk K) (a : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    (χ d a).MDifferentiable 𝓘(ℝ,E) (𝓡 2) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  have h := CompletionOrientedNormalFrame.surfaceChart_spec d a
  exact ⟨h.2.2.1.mdifferentiableOn (by simp), h.2.2.2.mdifferentiableOn (by simp)⟩

/-- The chosen Euclidean vector is the actual derivative of the inverse
normal chart, not an arbitrary preimage in an ambient coordinate map. -/
private theorem normalChartActualInverse_derivative {K : Representative}
    (d : ImmersedDisk K) (a p : Completion.Surface d) (hp : p ∈ (χ d a).target) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    ∀ X : TangentSpace (𝓡 2) p,
      let y := (χ d a).symm p
      let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
      mfderiv 𝓘(ℝ,E) (𝓡 2) (χ d a) y
        (N.symm (N (mfderiv (𝓡 2) 𝓘(ℝ,E) (χ d a).symm p X))) = X := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro X
  have h := (normalChart_differentiable d a).comp_symm_deriv hp
  have hg := congrArg
    (fun L : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p => L X) h
  let y := (χ d a).symm p
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let W := mfderiv (𝓡 2) 𝓘(ℝ,E) (χ d a).symm p X
  let L := mfderiv 𝓘(ℝ,E) (𝓡 2) (χ d a) y
  change @Eq E (L W) X at hg
  change @Eq E (L (N.symm (N W))) X
  rw [N.symm_apply_apply]
  exact hg

private theorem nativeEnd_range_open {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    IsOpen (range (iEnd d side)) := by
  let G := CompletionGeometryAssembly.geometryData d
  cases side with
  | false => exact G.innerOpenSurfaceEnd_openEmbedding.isOpen_range
  | true => exact G.outerOpenSurfaceEnd_openEmbedding.isOpen_range

/-- The exact global curvature already constructed from the actual chart
connection vanishes as an entire bilinear operator at every positive-end
point, including along the physical end differential. Nothing is asserted at
the zero-time seam. -/
theorem the_original_completed_disk_curvature_vanishes_on_its_native_positive_ends :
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
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u) ∧
      (∀ side (p : Completion.Surface d),
        p ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω p = 0) ∧
      (∀ side (q : Circle × Completion.PositiveTime),
        let i := CompletionNativeEndNormalMetric.endSurface d side
        let L := mfderiv Completion.surfaceEndModel (𝓡 2) i q
        (∀ᶠ p in 𝓝 (i q), Ω p = 0) ∧
        (ContinuousLinearMap.precomp ℝ L).comp ((Ω (i q)).comp L) = 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ω, ⟨hAlt, hEval⟩, hUnique⟩ :=
    the_original_completed_disk_has_its_chart_independent_scalar_normal_curvature d
  have hEnd : ∀ side (p : Completion.Surface d), p ∈ range (iEnd d side) → Ω p = 0 := by
    intro side p hp
    obtain ⟨q, hq⟩ := hp
    let e := χ d p
    let y := e.symm p
    let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
    have hTarget : p ∈ e.target := (CompletionOrientedNormalFrame.surfaceChart_spec d p).2.1
    have hSource : y ∈ e.source := e.symm.map_source hTarget
    have hRead : e y = p := e.right_inv hTarget
    have hRange : e y ∈ range (iEnd d side) := ⟨q, hq.trans hRead.symm⟩
    obtain ⟨ψ, _, _, _, hNative⟩ :=
      the_original_completed_disk_has_its_native_positive_end_flatness d side q
    obtain ⟨C, _, _, _, hCurl⟩ := hNative p y hSource hRange
    apply ContinuousLinearMap.ext
    intro X
    apply ContinuousLinearMap.ext
    intro Y
    let u := N (mfderiv (𝓡 2) 𝓘(ℝ,E) e.symm p X)
    let v := N (mfderiv (𝓡 2) 𝓘(ℝ,E) e.symm p Y)
    have h := (hEval p y hSource u v).trans (hCurl u v)
    change Ω (e y)
      (mfderiv 𝓘(ℝ,E) (𝓡 2) e y (N.symm u))
      (mfderiv 𝓘(ℝ,E) (𝓡 2) e y (N.symm v)) = 0 at h
    rw [show mfderiv 𝓘(ℝ,E) (𝓡 2) e y (N.symm u) = X from
      normalChartActualInverse_derivative d p p hTarget X,
      show mfderiv 𝓘(ℝ,E) (𝓡 2) e y (N.symm v) = Y from
      normalChartActualInverse_derivative d p p hTarget Y, hRead] at h
    simpa only [zero_apply] using h
  refine ⟨Ω, ⟨hAlt, hEval, hEnd, ?_⟩, ?_⟩
  · intro side q
    have hq : iEnd d side q ∈ range (iEnd d side) := ⟨q, rfl⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [(nativeEnd_range_open d side).mem_nhds hq] with p hp
      exact hEnd side p hp
    · apply ContinuousLinearMap.ext
      intro X
      apply ContinuousLinearMap.ext
      intro Y
      simp [hEnd side (iEnd d side q) hq]
  · intro Ω' hΩ'
    exact hUnique Ω' ⟨hΩ'.1, hΩ'.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskCurvatureVanishesOnItsNativePositiveEnds
