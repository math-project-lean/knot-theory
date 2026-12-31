import KnotHolonomy.ProofExecution20261113.OriginalOneFiberFlipFixesTheActualAdjointSignAndEveryLowerRow

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Elementwise Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalOneFiberFlipFixesTheActualAdjointSignAndEveryLowerRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallWindowRetainsBothTheSignAndTheExactSmallnessBound

private theorem inside_periodic_box :
    ∀ᶠ z in 𝓝 (0 : V), ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi := by
  refine Filter.eventually_all.mpr fun i => ?_
  have hc : Continuous (fun z : V => z.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hz : (0 : V).ofLp i ∈ Set.Ioo (-Real.pi) Real.pi := by
    change -Real.pi < 0 ∧ (0 : ℝ) < Real.pi
    exact ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
  exact hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hz)

private theorem near_flipped_symbol (s : ℝ) (W : Set V) (hW : IsOpen W)
    (hz : (0 : V) ∈ W) (P : V → Fin 4 → End)
    (hP₀ : ∀ j, P 0 j = signedPrincipal 1 (-s) j)
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun z => P z j) W) :
    ∀ᶠ z in 𝓝 (0 : V), ∀ j, ‖P z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16 := by
  refine Filter.eventually_all.mpr fun j => ?_
  have hc : ContinuousAt (fun z => P z j) (0 : V) :=
    (hP j).continuousOn.continuousAt (hW.mem_nhds hz)
  have hd : ContinuousAt (fun z => ‖P z j - signedPrincipal 1 (-s) j‖) (0 : V) :=
    (hc.sub continuousAt_const).norm
  have hzero : ‖P 0 j - signedPrincipal 1 (-s) j‖ < 1 / 16 := by
    rw [hP₀ j, sub_self, norm_zero]
    norm_num
  have hnear : ∀ᶠ z in 𝓝 (0 : V), ‖P z j - signedPrincipal 1 (-s) j‖ < 1 / 16 :=
    hd.tendsto.eventually (gt_mem_nhds hzero)
  exact hnear.mono fun _ h => le_of_lt h

private theorem local_source_memLp (r : ℝ) (H : V → C)
    (hc : ContinuousOn H (Metric.closedBall (0 : V) (4 * r))) :
    MemLp H 2 ((volume : Measure V).restrict (Metric.ball (0 : V) (4 * r))) := by
  let O := Metric.ball (0 : V) (4 * r)
  let _ : IsFiniteMeasure ((volume : Measure V).restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : V) (4 * r)).exists_bound_of_continuousOn hc
  have hO : MeasurableSet O := Metric.isOpen_ball.measurableSet
  have ho : ContinuousOn H O := hc.mono Metric.ball_subset_closedBall
  refine MemLp.of_bound (ho.aestronglyMeasurable hO) L ?_
  filter_upwards [ae_restrict_mem hO] with z hz
  exact hL z (Metric.ball_subset_closedBall hz)

/-- The pointwise equation survives on all of W. The same P, Q and H
supply a single admissible ball for the weak regularity argument. -/
theorem one_small_window_retains_both_the_sign_and_the_exact_smallness_bound :
    ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
    let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
      spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
    let H := fun x => -(spatialFiberFlip (F x))
    (∀ (u ψ : V → C) (x : V), x ∈ W → DifferentiableAt ℝ ψ x →
      (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x →
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
        ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ)) ∧
    ∃ r > 0, Metric.closedBall (0 : V) (4 * r) ⊆ W ∧
      let O₀ := Metric.ball (0 : V) (4 * r)
      let μ₀ := (volume : Measure V).restrict O₀
      (∀ j, ContDiffOn ℝ ∞ (fun z => P z j) O₀) ∧
      ContDiffOn ℝ ∞ Q O₀ ∧ ContDiffOn ℝ ∞ H O₀ ∧
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖P z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16) ∧
      MemLp H 2 μ₀ := by
  intro s hs W hW hz A D F hA₀ hA hD hF b P Q H
  obtain ⟨hP₀, hP, hQ, hH, hid⟩ :=
    one_fiber_flip_fixes_the_actual_adjoint_sign_and_every_lower_row
      s hs W hW hz A D F hA₀ hA hD hF
  have hsmall := near_flipped_symbol s W hW hz P hP₀ hP
  have hgood : W ∩ {z : V |
      (∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ j, ‖P z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16)} ∈ 𝓝 (0 : V) :=
    inter_mem (hW.mem_nhds hz) (inside_periodic_box.and hsmall)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let r := δ / 8
  have hr : 0 < r := by positivity
  have hsub : Metric.closedBall (0 : V) (4 * r) ⊆ Metric.ball (0 : V) δ :=
    Metric.closedBall_subset_ball (by dsimp [r]; linarith)
  have hclosed : Metric.closedBall (0 : V) (4 * r) ⊆ W :=
    fun _ hz' => (hball (hsub hz')).1
  have hopen : Metric.ball (0 : V) (4 * r) ⊆ W :=
    Metric.ball_subset_closedBall.trans hclosed
  refine ⟨hid, r, hr, hclosed, fun j => (hP j).mono hopen, hQ.mono hopen,
    hH.mono hopen, ?_, ?_, local_source_memLp r H (hH.continuousOn.mono hclosed)⟩
  · exact fun _ hz' => (hball (hsub hz')).2.1
  · exact fun _ hz' => (hball (hsub hz')).2.2

private theorem checkedExpected :
  ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
    let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
      spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
    let H := fun x => -(spatialFiberFlip (F x))
    (∀ (u ψ : V → C) (x : V), x ∈ W → DifferentiableAt ℝ ψ x →
      (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x →
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
        ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ)) ∧
    ∃ r > 0, Metric.closedBall (0 : V) (4 * r) ⊆ W ∧
      let O₀ := Metric.ball (0 : V) (4 * r)
      let μ₀ := (volume : Measure V).restrict O₀
      (∀ j, ContDiffOn ℝ ∞ (fun z => P z j) O₀) ∧
      ContDiffOn ℝ ∞ Q O₀ ∧ ContDiffOn ℝ ∞ H O₀ ∧
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖P z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16) ∧
      MemLp H 2 μ₀ := one_small_window_retains_both_the_sign_and_the_exact_smallness_bound

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallWindowRetainsBothTheSignAndTheExactSmallnessBound
