import KnotHolonomy.ProofExecution20261113.OriginalOneOrthonormalCoverScaleNormalizesAllAffineRowsEvenAtTheAxis

noncomputable section
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
local notation "V" => Model 4
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
open OriginalOneOrthonormalCoverScaleNormalizesAllAffineRowsEvenAtTheAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOrthonormalAxesRetainTheActualFullCoverSign

universe u

/-- The same normalized columns determine both the actual off-axis sign and
the Gram of the transported tangent vectors everywhere in the chosen ball. -/
theorem the_same_orthonormal_axes_retain_the_actual_full_cover_sign :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (c : V)
    (_hc : ASDGeometry.normalProjection c = 0)
    (R : ℝ) (_hR : 0 < R)
    (_hBall : Metric.ball c R ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.atlas.charts s
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
    let g := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∃ L : V ≃L[ℝ] V,
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let z := fun x : V => c + L x
      let G := fun x : V => affineCoverGram (CovariantSobolev.metricGram g (z x)) L
      G 0 = 1 ∧
      (∀ x, (G x).PosDef) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x i j, G x i j = originalCoverMetricLinear g (z x) (L (e i)) (L (e j))) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => (G x)⁻¹ i j)) ∧
      ∃ ϵ : ℝ, (ϵ = 1 ∨ ϵ = -1) ∧
        ∀ x : V, z x ∈ Metric.ball c R → ∀ hz : z x ∈ Off,
          let y : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart := ⟨z x, hz⟩
          let q := ASDAdjoint.coverPoint nu C.chart y
          let d := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart y (L (e i))
          (if 0 < ASDGeometry.orientationForm S.completion q d then (1 : ℝ) else -1) = ϵ ∧
          G x = (fun i j : Fin 4 => S.metricData.metric.tensor q (d i) (d j)) := by
  intro K disk nu omega S hGeom s c hc R hR hBall
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let g := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
  obtain ⟨L, h0, hp, hs, hpair, hi⟩ :=
    one_orthonormal_cover_scale_normalizes_all_affine_rows_even_at_the_axis g c
  obtain ⟨ϵ, hϵ, _, _, hsign⟩ :=
    same_original_affine_full_axis_hodge_sign_has_its_constant_smooth_extension
      S hGeom s c hc R hR hBall L
  refine ⟨L, h0, hp, hs, hpair, hi, ϵ, hϵ, ?_⟩
  intro x hx hz y q d
  exact ⟨hsign y hx,
    (same_actual_affine_cover_axes_have_the_retained_pullback_gram S hGeom s y L).symm⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (c : V)
    (_hc : ASDGeometry.normalProjection c = 0)
    (R : ℝ) (_hR : 0 < R)
    (_hBall : Metric.ball c R ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.atlas.charts s
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
    let g := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∃ L : V ≃L[ℝ] V,
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let z := fun x : V => c + L x
      let G := fun x : V => affineCoverGram (CovariantSobolev.metricGram g (z x)) L
      G 0 = 1 ∧
      (∀ x, (G x).PosDef) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x i j, G x i j = originalCoverMetricLinear g (z x) (L (e i)) (L (e j))) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => (G x)⁻¹ i j)) ∧
      ∃ ϵ : ℝ, (ϵ = 1 ∨ ϵ = -1) ∧
        ∀ x : V, z x ∈ Metric.ball c R → ∀ hz : z x ∈ Off,
          let y : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart := ⟨z x, hz⟩
          let q := ASDAdjoint.coverPoint nu C.chart y
          let d := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart y (L (e i))
          (if 0 < ASDGeometry.orientationForm S.completion q d then (1 : ℝ) else -1) = ϵ ∧
          G x = (fun i j : Fin 4 => S.metricData.metric.tensor q (d i) (d j)) := the_same_orthonormal_axes_retain_the_actual_full_cover_sign.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOrthonormalAxesRetainTheActualFullCoverSign
