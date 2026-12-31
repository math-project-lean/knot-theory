import KnotHolonomy.ProofExecution20261113.OriginalSmoothPlaneMetricAndOneFormExtendNearEachPoint
import KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open CompletionMetricCompatibleNormalConnection
open OriginalSmoothPlaneMetricAndOneFormExtendNearEachPoint
open OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalSurfaceMetricAndAngularFormAdmitSmoothPlaneExtensions

section PlaneChart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (Model 2) S]

-- The chart has the direction plane -> surface.  This map has model
-- vectors as inputs, so that it can be used for both slots of B and for
-- the single slot of the angular form.
private def chartDerivative (χ : OpenPartialHomeomorph (Model 2) S)
    (y : Model 2) : Model 2 →L[ℝ] TangentSpace (𝓡 2) (χ y) :=
  (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

private theorem chartDerivative_apply (χ : OpenPartialHomeomorph (Model 2) S)
    (y u : Model 2) :
    chartDerivative χ y u =
      mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u) :=
  rfl

-- Use the inverse on the actual target to prove injectivity.  The
-- argument never needs a choice of extension of the chart past its source.
private theorem chartDerivative_injective
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (hi : ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ χ.symm χ.target)
    (y : Model 2) (hy : y ∈ χ.source) :
    Injective (chartDerivative χ y) := by
  have he : χ.MDifferentiable 𝓘(ℝ, Model 2) (𝓡 2) :=
    ⟨hχ.mdifferentiableOn (by simp), hi.mdifferentiableOn (by simp)⟩
  have hd : Injective (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y) :=
    he.mfderiv_injective hy
  intro u v huv
  rw [chartDerivative_apply, chartDerivative_apply] at huv
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective (hd huv)

-- Carry out the two continuous linear compositions in the model of the
-- tangent fiber.  The evaluation formula below has the original
-- dependent tangent types and uses the actual chart derivative twice.
private def chartMetric
    (χ : OpenPartialHomeomorph (Model 2) S)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (y : Model 2) : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
  let L : Model 2 →L[ℝ] Model 2 := chartDerivative χ y
  let Q : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ := B (χ y)
  Q.bilinearComp L L

private theorem chartMetric_apply
    (χ : OpenPartialHomeomorph (Model 2) S)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (y u v : Model 2) :
    chartMetric χ B y u v = B (χ y) (chartDerivative χ y u) (chartDerivative χ y v) :=
  rfl

private theorem chartMetric_symmetric
    (χ : OpenPartialHomeomorph (Model 2) S)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (hs : ∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u)
    (y u v : Model 2) :
    chartMetric χ B y u v = chartMetric χ B y v u := by
  rw [chartMetric_apply, chartMetric_apply]
  exact hs (χ y) _ _

private theorem chartMetric_positive
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (hi : ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ χ.symm χ.target)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (hp : ∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u)
    (y : Model 2) (hy : y ∈ χ.source) (v : Model 2) (hv : v ≠ 0) :
    0 < chartMetric χ B y v v := by
  rw [chartMetric_apply]
  apply hp
  intro hz
  have h0 : chartDerivative χ y v = chartDerivative χ y 0 :=
    hz.trans (map_zero (chartDerivative χ y)).symm
  exact hv (chartDerivative_injective χ hχ hi y hy h0)

-- A fixed vector gives a smooth section of the model tangent bundle.
-- Only the restriction of this section to the chart source is needed.
private theorem constantDirection (U : Set (Model 2)) (w : Model 2) :
    ContMDiffOn 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2).tangent ∞
      (fun y : Model 2 => (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w⟩ :
        TangentBundle 𝓘(ℝ, Model 2) (Model 2))) U := by
  let V : ∀ y : Model 2, TangentSpace 𝓘(ℝ, Model 2) y :=
    fun y => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w
  apply (contMDiffOn_vectorSpace_iff_contDiffOn (V := V)).mpr
  exact contDiffOn_const (c := w)

variable [IsManifold (𝓡 2) ∞ S]

-- First use the tangent map within the domain of smoothness. On this
-- open domain, its fiber component is the unrestricted derivative in
-- chartDerivative. Keeping the base component gives a map into TS.
set_option maxHeartbeats 650000 in
private theorem chartDirection
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (w : Model 2) :
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2).tangent ∞
      (fun y => (⟨χ y, chartDerivative χ y w⟩ :
        TangentBundle (𝓡 2) S)) χ.source := by
  have ht := hχ.contMDiffOn_tangentMapWithin
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) χ.open_source.uniqueMDiffOn
  have hc := ht.comp (constantDirection χ.source w) (fun _ hy => hy)
  apply hc.congr
  intro y hy
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w
  change (⟨χ y, mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y v⟩ :
      TangentBundle (𝓡 2) S) =
    ⟨χ y, mfderivWithin 𝓘(ℝ, Model 2) (𝓡 2) χ χ.source y v⟩
  rw [mfderivWithin_of_mem_nhds (χ.open_source.mem_nhds hy)]

-- The sole smoothness hypothesis on B concerns its diagonal on the
-- tangent bundle. Composition along the preceding section supplies a
-- smooth scalar function for each fixed plane vector.
set_option maxHeartbeats 650000 in
private theorem chartMetric_diagonal
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (hd : ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) S => B x.proj x.2 x.2))
    (v : Model 2) :
    ContDiffOn ℝ ∞ (fun y => chartMetric χ B y v v) χ.source := by
  have h := hd.comp_contMDiffOn (chartDirection χ hχ v)
  have hq : ContDiffOn ℝ ∞
      (fun y => B (χ y) (chartDerivative χ y v) (chartDerivative χ y v))
      χ.source :=
    contMDiffOn_iff_contDiffOn.mp h
  apply hq.congr
  intro y _
  exact chartMetric_apply χ B y v v

-- Use a single plane extension for the chart and the given one-form.
-- The input α may fail to be smooth away from the target of this chart.
set_option maxHeartbeats 650000 in
private theorem extendInChart
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (hi : ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ χ.symm χ.target)
    (a : S) (ha : a ∈ χ.target)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (hs : ∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u)
    (hp : ∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u)
    (hd : ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) S => B x.proj x.2 x.2))
    (α : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (hα : ContDiffOn ℝ ∞ (fun y => (α (χ y)).comp (chartDerivative χ y)) χ.source) :
    ∃ (W : Set (Model 2)) (b : SmoothMetric (n := 2) (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ),
      IsOpen W ∧ χ.symm a ∈ W ∧ W ⊆ χ.source ∧ ContDiff ℝ ∞ A ∧
      (∀ y ∈ W, ∀ u : Model 2, A y u = α (χ y) (chartDerivative χ y u)) ∧
      ∀ y ∈ W, ∀ u v : Model 2,
        b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
          B (χ y) (chartDerivative χ y u) (chartDerivative χ y v) := by
  let β := fun y => (α (χ y)).comp (chartDerivative χ y)
  have hy : χ.symm a ∈ χ.source := χ.map_target ha
  have hsym : ∀ y ∈ χ.source, ∀ u v : Model 2,
      chartMetric χ B y u v = chartMetric χ B y v u :=
    fun y _ => chartMetric_symmetric χ B hs y
  have hpos := chartMetric_positive χ hχ hi B hp
  have hdiag := chartMetric_diagonal χ hχ B hd
  obtain ⟨W, b, A, hW, haW, hWU, hA, hβ, hb⟩ :=
    smooth_plane_metric_and_one_form_extend_near_each_point
      χ.source (χ.symm a) hy χ.open_source (chartMetric χ B) β
        hsym hpos hdiag hα
  refine ⟨W, b, A, hW, haW, hWU, hA, ?_, ?_⟩
  · intro y hyW u
    have he : A y = β y := hβ hyW
    exact DFunLike.congr_fun he u
  · intro y hyW u v
    exact (hb y hyW u v).trans (chartMetric_apply χ B y u v)

end PlaneChart

-- For each preferred chart use its own oriented normal frame and the
-- corresponding coefficient of the metric normal connection.
set_option maxHeartbeats 650000 in
theorem surface_metric_and_angular_form_admit_smooth_plane_extensions :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) →
    (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) →
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) →
    ∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∃ (W : Set (Model 2)) (b : SmoothMetric (n := 2) (Model 2))
        (A : Model 2 → Model 2 →L[ℝ] ℝ),
        IsOpen W ∧ χ.symm a ∈ W ∧ W ⊆ χ.source ∧ ContDiff ℝ ∞ A ∧
        (∀ y ∈ W, ∀ u : Model 2, A y u = α a (χ y) (J y u)) ∧
        ∀ y ∈ W, ∀ u v : Model 2,
          b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
            B (χ y) (J y u) (J y v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro B hs hp hd a
  let χ := surfaceChart d a
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  obtain ⟨_, ha, hχ, hi⟩ := surfaceChart_spec d a
  have hα : ContDiffOn ℝ ∞
      (fun y => (α (χ y)).comp (chartDerivative χ y)) χ.source :=
    (normal_angular_coefficients_are_smooth_in_surface_charts d).1 a
  exact extendInChart χ hχ hi a ha B hs hp hd α hα

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) →
    (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) →
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) →
    ∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∃ (W : Set (Model 2)) (b : SmoothMetric (n := 2) (Model 2))
        (A : Model 2 → Model 2 →L[ℝ] ℝ),
        IsOpen W ∧ χ.symm a ∈ W ∧ W ⊆ χ.source ∧ ContDiff ℝ ∞ A ∧
        (∀ y ∈ W, ∀ u : Model 2, A y u = α a (χ y) (J y u)) ∧
        ∀ y ∈ W, ∀ u v : Model 2,
          b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
            B (χ y) (J y u) (J y v) := surface_metric_and_angular_form_admit_smooth_plane_extensions

end KnotHolonomy.ProofExecution20261113.OriginalSurfaceMetricAndAngularFormAdmitSmoothPlaneExtensions
