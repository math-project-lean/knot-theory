import KnotHolonomy.ProofExecution20261113.OriginalTheWeakPhysicalRowsAdmitTheirActualCutOffTranslatedDifferenceOnAllFourCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000
open OriginalTheWeakPhysicalRowsAdmitTheirActualCutOffTranslatedDifferenceOnAllFourCoordinates
open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate (derivativeRead)
set_option maxHeartbeats 65000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInteriorCutoffGivesAllActualDifferenceRowsAndTheirNormalizedWeakGraphs

private theorem interior_bump (a : E4) (d : ℝ) (hd : 0 < d) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball a (4*d) ∧
      (∀ x ∈ Metric.ball a (3*d), χ x = 1) := by
  have h₁ : 0 < 3*d := by linarith
  have h₂ : 3*d < (7/2)*d := by linarith
  have h₃ : (7/2)*d < 4*d := by linarith
  let χ : ContDiffBump a := ⟨3*d, (7/2)*d, h₁, h₂⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball h₃
  · intro x hx
    apply χ.one_of_mem_closedBall
    exact Metric.ball_subset_closedBall hx

/-- The strict part of the estimate comes from the support inclusion.
The displacement may attain the full radius d. -/
private theorem inside_buffer {a : E4} {d : ℝ} {χ : E4 → ℝ}
    (hs : tsupport χ ⊆ Metric.ball a (4*d))
    (h : E4) (hh : ‖h‖ ≤ d) :
    ∀ x ∈ tsupport χ, x + h ∈ Metric.ball a (5*d) := by
  intro x hx
  have h₁ : dist x a < 4*d := Metric.mem_ball.mp (hs hx)
  have h₂ : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  apply Metric.mem_ball.mpr
  calc
    dist (x + h) a ≤ dist (x + h) x + dist x a := dist_triangle _ _ _
    _ = ‖h‖ + dist x a := by rw [h₂]
    _ < 5*d := by linarith

private theorem flat_interior {a : E4} {r : ℝ} {χ : E4 → ℝ}
    (hone : ∀ x ∈ Metric.ball a r, χ x = 1) :
    ∀ x ∈ Metric.ball a r, ∀ j, coordinateDerivative χ j x = 0 := by
  intro x hx j
  have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact hone y hy
  unfold coordinateDerivative
  rw [he.fderiv_eq (𝕜 := ℝ)]
  simp

/-- Move the scalar through each of the two absolutely convergent
integrals. No cancellation or division by the scalar is needed. -/
private theorem scale_row {v K : E4 → ℝ} {j : Fin 4}
    (hw : lebesgueWeakJet Set.univ v K j) (t : ℝ) :
    WholeWeakRow Set.univ j (fun x => t * v x) (fun x => t * K x) := by
  have hrow := (the_actual_local_tests_are_the_same_whole_supported_tests
    Set.univ isOpen_univ j v K).mp hw
  intro φ hφ hc hs
  obtain ⟨ha, hb, he⟩ := hrow φ hφ hc hs
  let A := fun x => K x * φ x
  let B := fun x => v x * derivativeRead φ j x
  change Integrable A volume at ha
  change Integrable B volume at hb
  change (∫ x, A x) = -(∫ x, B x) at he
  have eA : (fun x => t * K x * φ x) = (fun x => t * A x) := by
    funext x
    exact mul_assoc t (K x) (φ x)
  have eB : (fun x => t * v x * derivativeRead φ j x) = (fun x => t * B x) := by
    funext x
    exact mul_assoc t (v x) (derivativeRead φ j x)
  change Integrable (fun x => t * K x * φ x) volume ∧
    Integrable (fun x => t * v x * derivativeRead φ j x) volume ∧
    (∫ x, t * K x * φ x) = -(∫ x, t * v x * derivativeRead φ j x)
  rw [eA, eB]
  refine ⟨ha.const_mul t, hb.const_mul t, ?_⟩
  rw [integral_const_mul, integral_const_mul, he, mul_neg]

theorem one_buffer_cutoff_gives_the_real_sixth_power_graph_for_every_translation_and_every_scale :
  ∀ (a : E4) (d : ℝ), 0 < d →
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball a (4*d) ∧ (∀ x ∈ Metric.ball a (3*d), χ x = 1) ∧
      ∀ h : E4, ‖h‖ ≤ d →
      let Ω := Metric.ball a (5*d)
      (∀ x ∈ tsupport χ, x + h ∈ Ω) ∧
      ∀ (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
      let μ : Measure E4 := volume
      (∀ i, MemLp (u i) 6 (μ.restrict Ω)) →
      (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧ lebesgueWeakJet Ω (u i) (J j i) j) →
      let v := fun (i : Fin 4) (x : E4) => χ x * (u i (x + h) - u i x)
      let K := fun (j i : Fin 4) (x : E4) =>
        coordinateDerivative χ j x * (u i (x + h) - u i x) +
          χ x * (J j i (x + h) - J j i x)
      ∀ t : ℝ,
      let w := fun (i : Fin 4) (x : E4) => t * v i x
      let D := fun (j i : Fin 4) (x : E4) => t * K j i x
      (∀ i, MemLp (w i) 4 μ ∧ MemLp (w i) 6 μ) ∧
      (∀ j i, MemLp (D j i) 2 μ ∧ MemLp (D j i) 6 μ ∧
        lebesgueWeakJet Set.univ (w i) (D j i) j) ∧
      (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => D j i x * φ x) μ ∧
        Integrable (fun x => w i x * derivativeRead φ j x) μ ∧
        (∫ x, D j i x * φ x ∂μ) = -(∫ x, w i x * derivativeRead φ j x ∂μ)) ∧
      ∀ x ∈ Metric.ball a (3*d), ∀ i, w i x = t * (u i (x + h) - u i x) ∧
        ∀ j, D j i x = t * (J j i (x + h) - J j i x) := by
  intro a d hd
  obtain ⟨χ, hχ, hc, hs, hone⟩ := interior_bump a d hd
  refine ⟨χ, hχ, hc, hs, hone, ?_⟩
  intro h hh Ω
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hsub : tsupport χ ⊆ Ω := by
    apply hs.trans
    exact Metric.ball_subset_ball (by linarith : 4*d ≤ 5*d)
  have ht : ∀ x ∈ tsupport χ, x + h ∈ Ω := inside_buffer hs h hh
  refine ⟨ht, ?_⟩
  intro u J μ hu hJ v K t w D
  have hgraph : ∀ i, MemLp (v i) 4 μ ∧ MemLp (v i) 6 μ ∧
      ∀ j, MemLp (K j i) 2 μ ∧ MemLp (K j i) 6 μ ∧
        lebesgueWeakJet Set.univ (v i) (K j i) j := by
    intro i
    exact the_same_local_sixth_power_weak_rows_have_the_literal_global_translated_product_derivatives
      Ω hΩ χ (u i) (fun j => J j i) h hχ hc hsub ht (hu i) (fun j => hJ j i)
  have hscaled : ∀ j i, WholeWeakRow Set.univ j (w i) (D j i) := by
    intro j i
    exact scale_row ((hgraph i).2.2 j).2.2 t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hgraph i).1.const_mul t, (hgraph i).2.1.const_mul t⟩
  · intro j i
    obtain ⟨h₂, h₆, _⟩ := (hgraph i).2.2 j
    exact ⟨h₂.const_mul t, h₆.const_mul t,
      (the_actual_local_tests_are_the_same_whole_supported_tests
        Set.univ isOpen_univ j (w i) (D j i)).mpr (hscaled j i)⟩
  · intro i j φ hφ hcφ
    exact hscaled j i φ hφ hcφ (Set.subset_univ _)
  · intro x hx i
    have hval := hone x hx
    constructor
    · simp only [w, v, hval, one_mul]
    · intro j
      have hdχ := flat_interior hone x hx j
      simp only [D, K, hval, hdχ, zero_mul, one_mul, zero_add]

end KnotHolonomy.ProofExecution20261113.OriginalOneInteriorCutoffGivesAllActualDifferenceRowsAndTheirNormalizedWeakGraphs
