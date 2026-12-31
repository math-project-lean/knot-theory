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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothPlaneMetricAndOneFormExtendNearEachPoint

-- A global evaluation point for the coefficients.  Only the base point
-- moves.  In particular the two vector arguments of g will still be
-- arbitrary plane vectors even where this map is constant.
private def evaluationPoint (p : Model 2) (χ : ContDiffBump p)
    (y : Model 2) : Model 2 :=
  p + χ y • (y - p)

private theorem evaluationPoint_smooth (p : Model 2) (χ : ContDiffBump p) :
    ContDiff ℝ ∞ (evaluationPoint p χ) := by
  have hsub : ContDiff ℝ ∞ (fun y : Model 2 => y - p) :=
    contDiff_id.sub contDiff_const
  exact contDiff_const.add (χ.contDiff.smul hsub)

private theorem evaluationPoint_dist (p : Model 2) (χ : ContDiffBump p)
    (y : Model 2) :
    dist (evaluationPoint p χ y) p ≤ dist y p := by
  rw [dist_eq_norm, dist_eq_norm, evaluationPoint, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

-- Outside the outer ball the evaluation point is p, including on the
-- boundary.  Inside, the preceding distance bound keeps it in the ball.
private theorem evaluationPoint_range (p : Model 2) (χ : ContDiffBump p)
    (y : Model 2) :
    evaluationPoint p χ y ∈ Metric.ball p χ.rOut := by
  by_cases hy : dist y p < χ.rOut
  · exact Metric.mem_ball.mpr ((evaluationPoint_dist p χ y).trans_lt hy)
  · have hz : χ y = 0 := χ.zero_of_le_dist (le_of_not_gt hy)
    have he : evaluationPoint p χ y = p := by
      rw [evaluationPoint, hz, zero_smul, add_zero]
    rw [he]
    exact Metric.mem_ball_self χ.rOut_pos

private theorem evaluationPoint_eqOn (p : Model 2) (χ : ContDiffBump p) :
    EqOn (evaluationPoint p χ) id (Metric.ball p χ.rIn) := by
  intro y hy
  have ho : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  change p + χ y • (y - p) = y
  rw [ho, one_smul, add_comm, sub_add_cancel]

private theorem planeNeighborhood (U : Set (Model 2)) (p : Model 2)
    (hp : p ∈ U) (hU : IsOpen U) :
    ∃ (W : Set (Model 2)) (h : Model 2 → Model 2),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ h ∧
      (∀ y, h y ∈ U) ∧ EqOn h id W := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let χ : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hi : Metric.ball p χ.rIn ⊆ Metric.ball p χ.rOut :=
    Metric.ball_subset_ball χ.rIn_lt_rOut.le
  refine ⟨Metric.ball p χ.rIn, evaluationPoint p χ, Metric.isOpen_ball,
    Metric.mem_ball_self χ.rIn_pos, hi.trans hball, evaluationPoint_smooth p χ,
    ?_, evaluationPoint_eqOn p χ⟩
  intro y
  exact hball (evaluationPoint_range p χ y)

-- Polarization uses symmetry at just the point at which the form is
-- evaluated.  Thus it applies to the extended coefficients without any
-- assumption on the original coefficients outside their domain.
private theorem polarize
    (Q : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hs : ∀ u v : Model 2, Q u v = Q v u) (u v : Model 2) :
    Q u v = (Q (u + v) (u + v) - Q u u - Q v v) / 2 := by
  simp only [map_add, add_apply]
  rw [hs v u]
  ring

private theorem mixedSmooth
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hs : ∀ y u v : Model 2, g y u v = g y v u)
    (hd : ∀ v : Model 2, ContDiff ℝ ∞ (fun y => g y v v))
    (u v : Model 2) :
    ContDiff ℝ ∞ (fun y => g y u v) := by
  have he : (fun y => g y u v) =
      (fun y => (g y (u + v) (u + v) - g y u u - g y v v) / 2) := by
    funext y
    exact polarize (g y) (hs y) u v
  rw [he]
  exact (((hd (u + v)).sub (hd u)).sub (hd v)).div_const 2

-- The inverse extended model chart is the identity.  Compute the
-- derivative appearing in the definition of the actual chart frame.
private theorem modelFrame (a y : Model 2) (i : Fin 2) :
    chartFrame (n := 2) a y i =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  change mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) (id : Model 2 → Model 2) y v = v
  rw [mfderiv_id]
  rfl

-- Model tangent spaces carry the canonical linear identification with
-- the plane.  Keep this identification explicit in all readback laws.
private def planeTensor
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ) (y : Model 2) :
    TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ :=
  g y

private theorem planeTensor_apply
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ) (y u v : Model 2) :
    planeTensor g y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) = g y u v :=
  rfl

private theorem planeTensor_symmetric
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hs : ∀ y u v : Model 2, g y u v = g y v u)
    (y : Model 2) (u v : TangentSpace (𝓡 2) y) :
    planeTensor g y u v = planeTensor g y v u := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  exact hs y (e u) (e v)

private theorem planeTensor_positive
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hp : ∀ y v : Model 2, v ≠ 0 → 0 < g y v v)
    (y : Model 2) (v : TangentSpace (𝓡 2) y) (hv : v ≠ 0) :
    0 < planeTensor g y v v := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  have he : e v ≠ 0 := by
    intro hz
    exact hv (e.injective (hz.trans (map_zero e).symm))
  exact hp y (e v) he

set_option maxHeartbeats 650000 in
private theorem planeTensor_coefficients
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hs : ∀ y u v : Model 2, g y u v = g y v u)
    (hd : ∀ v : Model 2, ContDiff ℝ ∞ (fun y => g y v v))
    (a : Model 2) (i j : Fin 2) :
    ContDiffOn ℝ ∞
      (fun y : Model 2 => planeTensor g ((extChartAt (𝓡 2) a).symm y)
        (chartFrame a y i) (chartFrame a y j))
      (extChartAt (𝓡 2) a).target := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc : ContDiffOn ℝ ∞ (fun y => g y (e i) (e j))
      (extChartAt (𝓡 2) a).target :=
    (mixedSmooth g hs hd (e i) (e j)).contDiffOn
  apply hc.congr
  intro y _
  rw [modelFrame a y i, modelFrame a y j]
  exact planeTensor_apply g y (e i) (e j)

-- Package the coefficient proof into the metric required by the cone
-- tensor.  No cutoff factor multiplies a tangent vector.
private def planeMetric
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hs : ∀ y u v : Model 2, g y u v = g y v u)
    (hp : ∀ y v : Model 2, v ≠ 0 → 0 < g y v v)
    (hd : ∀ v : Model 2, ContDiff ℝ ∞ (fun y => g y v v)) :
    SmoothMetric (n := 2) (Model 2) where
  tensor := planeTensor g
  symmetric := planeTensor_symmetric g hs
  positive := planeTensor_positive g hp
  coefficients_smooth := planeTensor_coefficients g hs hd

private theorem extendMetric
    (U : Set (Model 2)) (h : Model 2 → Model 2)
    (hh : ContDiff ℝ ∞ h) (hU : ∀ y, h y ∈ U)
    (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (hs : ∀ y ∈ U, ∀ u v : Model 2, g y u v = g y v u)
    (hp : ∀ y ∈ U, ∀ v : Model 2, v ≠ 0 → 0 < g y v v)
    (hd : ∀ v : Model 2, ContDiffOn ℝ ∞ (fun y => g y v v) U) :
    ∃ b : SmoothMetric (n := 2) (Model 2),
      ∀ y u v : Model 2,
        b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) = g (h y) u v := by
  let G := fun y => g (h y)
  have hsym : ∀ y u v : Model 2, G y u v = G y v u :=
    fun y => hs (h y) (hU y)
  have hpos : ∀ y v : Model 2, v ≠ 0 → 0 < G y v v :=
    fun y => hp (h y) (hU y)
  have hdiag : ∀ v : Model 2, ContDiff ℝ ∞ (fun y => G y v v) :=
    fun v => (hd v).comp_contDiff hh hU
  refine ⟨planeMetric G hsym hpos hdiag, ?_⟩
  intro y u v
  exact planeTensor_apply G y u v

-- Use precisely the same neighborhood and evaluation point for both
-- the one-form and the metric, so the two equalities hold together.
set_option maxHeartbeats 650000 in
theorem smooth_plane_metric_and_one_form_extend_near_each_point :
∀ (U : Set (Model 2)) (p : Model 2), p ∈ U → IsOpen U →
  ∀ (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (α : Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ y ∈ U, ∀ u v : Model 2, g y u v = g y v u) →
    (∀ y ∈ U, ∀ v : Model 2, v ≠ 0 → 0 < g y v v) →
    (∀ v : Model 2, ContDiffOn ℝ ∞ (fun y => g y v v) U) →
    ContDiffOn ℝ ∞ α U →
    ∃ (W : Set (Model 2)) (b : SmoothMetric (n := 2) (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ A ∧ EqOn A α W ∧
      ∀ y ∈ W, ∀ u v : Model 2,
        b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) = g y u v := by
  intro U p hp hU g α hs hpos hd hα
  obtain ⟨W, h, hW, hpW, hWU, hh, hmap, hid⟩ := planeNeighborhood U p hp hU
  obtain ⟨b, hb⟩ := extendMetric U h hh hmap g hs hpos hd
  let A := α ∘ h
  have hA : ContDiff ℝ ∞ A := hα.comp_contDiff hh hmap
  have hread : EqOn A α W := by
    intro y hy
    exact congrArg α (hid hy)
  refine ⟨W, b, A, hW, hpW, hWU, hA, hread, ?_⟩
  intro y hy u v
  have he : h y = y := hid hy
  rw [hb y u v, he]

private theorem checkedExpected :
  ∀ (U : Set (Model 2)) (p : Model 2), p ∈ U → IsOpen U →
  ∀ (g : Model 2 → Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ)
    (α : Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ y ∈ U, ∀ u v : Model 2, g y u v = g y v u) →
    (∀ y ∈ U, ∀ v : Model 2, v ≠ 0 → 0 < g y v v) →
    (∀ v : Model 2, ContDiffOn ℝ ∞ (fun y => g y v v) U) →
    ContDiffOn ℝ ∞ α U →
    ∃ (W : Set (Model 2)) (b : SmoothMetric (n := 2) (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ A ∧ EqOn A α W ∧
      ∀ y ∈ W, ∀ u v : Model 2,
        b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) = g y u v := smooth_plane_metric_and_one_form_extend_near_each_point

end KnotHolonomy.ProofExecution20261113.OriginalSmoothPlaneMetricAndOneFormExtendNearEachPoint
