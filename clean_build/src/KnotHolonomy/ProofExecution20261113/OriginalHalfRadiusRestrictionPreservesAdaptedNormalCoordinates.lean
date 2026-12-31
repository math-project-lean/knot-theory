import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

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
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusRestrictionPreservesAdaptedNormalCoordinates

-- The cut is open in the whole four-dimensional model, including the axis.
set_option maxHeartbeats 900000 in
private theorem openHalfRadius (s : ℝ) :
    IsOpen {z : Model 4 | normalRadius z < s / 2} := by
  have h₂ : Continuous (fun z : Model 4 => z 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2
  have h₃ : Continuous (fun z : Model 4 => z 3) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3
  have hr : Continuous normalRadius := by
    unfold normalRadius
    exact Real.continuous_sqrt.comp ((h₂.pow 2).add (h₃.pow 2))
  exact isOpen_lt hr (continuous_const (y := s / 2))

set_option maxHeartbeats 900000 in
private theorem axisInside (s : ℝ) (hs : 0 < s) (z : Model 4)
    (hz₂ : z 2 = 0) (hz₃ : z 3 = 0) :
    z ∈ {w : Model 4 | normalRadius w < s / 2} := by
  have hr : normalRadius z = 0 := by
    simp [normalRadius, hz₂, hz₃]
  change normalRadius z < s / 2
  rw [hr]
  exact half_pos hs

-- Recover the old coordinate from target membership before applying surface_iff.
-- This works for every point of the immersed surface in the old target.
set_option maxHeartbeats 900000 in
private theorem surfaceInside :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (s : ℝ), 0 < s →
  ∀ (C : AdaptedNormalChart G) (x : Completion.Surface d),
    Completion.surfaceMap d x ∈ C.chart.target →
    normalRadius (C.chart.symm (Completion.surfaceMap d x)) < s / 2 := by
  intro K d
  dsimp only
  intro s hs C x hx
  let y := Completion.surfaceMap d x
  let z := C.chart.symm y
  have hz : z ∈ C.chart.source := C.chart.map_target hx
  have hy : C.chart z = y := C.chart.right_inv hx
  have hmem : C.chart z ∈ range (Completion.surfaceMap d) := ⟨x, hy.symm⟩
  obtain ⟨hz₂, hz₃⟩ := (C.surface_iff z hz).mp hmem
  exact axisInside s hs z hz₂ hz₃

-- In the actual restricted chart, both the complement point and its tangent
-- map reduce to the original terms. Keep the dependent evaluations here so
-- a later consumer need not identify two tangent fibers by rewriting.
set_option maxHeartbeats 900000 in
private theorem cutWithEvaluations :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ) (C : AdaptedNormalChart G),
    ∃ E : AdaptedNormalChart G,
      (∀ z, E.chart z = C.chart z) ∧
      (∀ y, E.chart.symm y = C.chart.symm y) ∧
      E.chart.source = C.chart.source ∩ {z | normalRadius z < s / 2} ∧
      E.chart.target = C.chart.target ∩
        C.chart.symm ⁻¹' {z | normalRadius z < s / 2} ∧
      ∀ (z : Model 4) (hz' : z ∈ E.chart.source)
        (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        normalChartPoint G E z hz' hn = normalChartPoint G C z hz hn ∧
        (∀ u : Model 4,
          (normalChartVector G E z hz' hn u : Model 4) =
            normalChartVector G C z hz hn u) ∧
        (Bijective (normalChartVector G E z hz' hn) ↔
          Bijective (normalChartVector G C z hz hn)) ∧
        (∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
            (u v : Model 4),
          B (normalChartPoint G E z hz' hn)
            (normalChartVector G E z hz' hn u)
            (normalChartVector G E z hz' hn v) =
          B (normalChartPoint G C z hz hn)
            (normalChartVector G C z hz hn u)
            (normalChartVector G C z hz hn v)) ∧
        (∀ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (u : Model 4),
          η (normalChartPoint G E z hz' hn)
            (normalChartVector G E z hz' hn u) =
          η (normalChartPoint G C z hz hn)
            (normalChartVector G C z hz hn u)) ∧
        ∀ R : P → ℝ, R (normalChartPoint G E z hz' hn) =
          R (normalChartPoint G C z hz hn) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  dsimp only
  intro s C
  let W := {z : Model 4 | normalRadius z < s / 2}
  let F := C.chart.restrOpen W (openHalfRadius s)
  have hsrc : F.source ⊆ C.chart.source := fun _ hz => hz.1
  have htgt : F.target ⊆ C.chart.target := fun _ hy => hy.1
  let E : AdaptedNormalChart G :=
    { chart := F
      smooth := C.smooth.mono hsrc
      smooth_inverse := C.smooth_inverse.mono htgt
      surface_iff := fun z hz => C.surface_iff z (hsrc hz) }
  refine ⟨E, fun _ => rfl, fun _ => rfl, rfl, rfl, ?_⟩
  intro z hz' hz hn
  let q := normalChartPoint G C z hz hn
  let V : Model 4 → TangentSpace (𝓡 4) q := normalChartVector G C z hz hn
  have hq : normalChartPoint G E z hz' hn = q := rfl
  have hv : ∀ u : Model 4, (normalChartVector G E z hz' hn u : Model 4) = V u :=
    fun _ => rfl
  refine ⟨hq, hv, ?_, ?_, ?_, ?_⟩
  · change Bijective V ↔ Bijective V
    exact Iff.rfl
  · intro B u v
    change B q (V u) (V v) = B q (V u) (V v)
    rfl
  · intro η u
    change η q (V u) = η q (V u)
    rfl
  · intro R
    exact congrArg R hq

-- The inverse-image description using the entire restricted source will also
-- apply where a consumer has only the old target membership available.
set_option maxHeartbeats 900000 in
private theorem inverseSource :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (C E : AdaptedNormalChart G) (s : ℝ),
    E.chart.source = C.chart.source ∩ {z | normalRadius z < s / 2} →
    E.chart.target = C.chart.target ∩
      C.chart.symm ⁻¹' {z | normalRadius z < s / 2} →
    E.chart.target = C.chart.target ∩ C.chart.symm ⁻¹' E.chart.source := by
  intro K d
  dsimp only
  intro C E s hsrc htgt
  apply Set.Subset.antisymm
  · intro y hy
    rw [htgt] at hy
    have htarget : y ∈ C.chart.target := hy.1
    have hold : C.chart.symm y ∈ C.chart.source := C.chart.map_target htarget
    have hnew : C.chart.symm y ∈ E.chart.source := by
      rw [hsrc]
      exact ⟨hold, hy.2⟩
    exact ⟨htarget, hnew⟩
  · intro y hy
    have hnew : C.chart.symm y ∈ E.chart.source := hy.2
    rw [hsrc] at hnew
    rw [htgt]
    exact ⟨hy.1, hnew.2⟩

-- Recovering target membership from the restricted source does not require
-- injectivity of surfaceMap. Only the inverse of the ambient chart is used.
set_option maxHeartbeats 900000 in
private theorem sameSurfaceTargets :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (s : ℝ), 0 < s →
  ∀ (C E : AdaptedNormalChart G),
    E.chart.source = C.chart.source ∩ {z | normalRadius z < s / 2} →
    E.chart.target = C.chart.target ∩ C.chart.symm ⁻¹' E.chart.source →
    ∀ x : Completion.Surface d,
      Completion.surfaceMap d x ∈ E.chart.target ↔
        Completion.surfaceMap d x ∈ C.chart.target := by
  intro K d
  dsimp only
  intro s hs C E hsrc hinv x
  rw [hinv]
  constructor
  · intro hx
    exact hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    change C.chart.symm (Completion.surfaceMap d x) ∈ E.chart.source
    rw [hsrc]
    exact ⟨C.chart.map_target hx, surfaceInside d s hs C x hx⟩

set_option maxHeartbeats 900000 in
/-- Restrict one adapted chart to the open half-radius disk. The old and new
source proofs are independent, as needed for evaluating fields obtained on
the larger tube and comparing them to the metric on the smaller one. -/
theorem restrictToHalfRadius :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ C : AdaptedNormalChart G,
    ∃ E : AdaptedNormalChart G,
      (∀ z, E.chart z = C.chart z) ∧
      (∀ y, E.chart.symm y = C.chart.symm y) ∧
      E.chart.source = C.chart.source ∩ {z | normalRadius z < s / 2} ∧
      E.chart.target = C.chart.target ∩
        C.chart.symm ⁻¹' {z | normalRadius z < s / 2} ∧
      E.chart.target = C.chart.target ∩ C.chart.symm ⁻¹' E.chart.source ∧
      (∀ z : Model 4, z 2 = 0 → z 3 = 0 →
        (z ∈ E.chart.source ↔ z ∈ C.chart.source)) ∧
      (∀ x : Completion.Surface d,
        Completion.surfaceMap d x ∈ E.chart.target ↔
          Completion.surfaceMap d x ∈ C.chart.target) ∧
      (∀ z ∈ E.chart.source, z ∈ C.chart.source ∧ normalRadius z < s / 2) ∧
      ∀ (z : Model 4) (hz' : z ∈ E.chart.source)
        (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        normalChartPoint G E z hz' hn = normalChartPoint G C z hz hn ∧
        (∀ u : Model 4,
          (normalChartVector G E z hz' hn u : Model 4) =
            normalChartVector G C z hz hn u) ∧
        (Bijective (normalChartVector G E z hz' hn) ↔
          Bijective (normalChartVector G C z hz hn)) ∧
        (∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
            (u v : Model 4),
          B (normalChartPoint G E z hz' hn)
            (normalChartVector G E z hz' hn u)
            (normalChartVector G E z hz' hn v) =
          B (normalChartPoint G C z hz hn)
            (normalChartVector G C z hz hn u)
            (normalChartVector G C z hz hn v)) ∧
        (∀ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (u : Model 4),
          η (normalChartPoint G E z hz' hn)
            (normalChartVector G E z hz' hn u) =
          η (normalChartPoint G C z hz hn)
            (normalChartVector G C z hz hn u)) ∧
        ∀ R : P → ℝ, R (normalChartPoint G E z hz' hn) =
          R (normalChartPoint G C z hz hn) := by
  intro K d
  dsimp only
  intro s hs C
  obtain ⟨E, hf, hi, hsrc, htgt, heval⟩ := cutWithEvaluations d s C
  have hinv := inverseSource d C E s hsrc htgt
  refine ⟨E, hf, hi, hsrc, htgt, hinv, ?_, ?_, ?_, heval⟩
  · intro z hz₂ hz₃
    rw [hsrc]
    constructor
    · intro hz
      exact hz.1
    · intro hz
      exact ⟨hz, axisInside s hs z hz₂ hz₃⟩
  · exact sameSurfaceTargets d s hs C E hsrc hinv
  · intro z hz
    rw [hsrc] at hz
    exact hz

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ C : AdaptedNormalChart G,
    ∃ E : AdaptedNormalChart G,
      (∀ z, E.chart z = C.chart z) ∧
      (∀ y, E.chart.symm y = C.chart.symm y) ∧
      E.chart.source = C.chart.source ∩ {z | normalRadius z < s / 2} ∧
      E.chart.target = C.chart.target ∩
        C.chart.symm ⁻¹' {z | normalRadius z < s / 2} ∧
      E.chart.target = C.chart.target ∩ C.chart.symm ⁻¹' E.chart.source ∧
      (∀ z : Model 4, z 2 = 0 → z 3 = 0 →
        (z ∈ E.chart.source ↔ z ∈ C.chart.source)) ∧
      (∀ x : Completion.Surface d,
        Completion.surfaceMap d x ∈ E.chart.target ↔
          Completion.surfaceMap d x ∈ C.chart.target) ∧
      (∀ z ∈ E.chart.source, z ∈ C.chart.source ∧ normalRadius z < s / 2) ∧
      ∀ (z : Model 4) (hz' : z ∈ E.chart.source)
        (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        normalChartPoint G E z hz' hn = normalChartPoint G C z hz hn ∧
        (∀ u : Model 4,
          (normalChartVector G E z hz' hn u : Model 4) =
            normalChartVector G C z hz hn u) ∧
        (Bijective (normalChartVector G E z hz' hn) ↔
          Bijective (normalChartVector G C z hz hn)) ∧
        (∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
            (u v : Model 4),
          B (normalChartPoint G E z hz' hn)
            (normalChartVector G E z hz' hn u)
            (normalChartVector G E z hz' hn v) =
          B (normalChartPoint G C z hz hn)
            (normalChartVector G C z hz hn u)
            (normalChartVector G C z hz hn v)) ∧
        (∀ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (u : Model 4),
          η (normalChartPoint G E z hz' hn)
            (normalChartVector G E z hz' hn u) =
          η (normalChartPoint G C z hz hn)
            (normalChartVector G C z hz hn u)) ∧
        ∀ R : P → ℝ, R (normalChartPoint G E z hz' hn) =
          R (normalChartPoint G C z hz hn) := restrictToHalfRadius

end KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusRestrictionPreservesAdaptedNormalCoordinates
