import KnotHolonomy.ProofExecution20261113.OriginalPositiveSmoothDensityRemovesTheLastScalarFrameChoice
import KnotHolonomy.ProofExecution20261113.OriginalTheSmoothPositiveInverseMetricDensityIsTheOnlyRegularChartCoefficient

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourWeakScalarRowsOnlyUseTestsOutsideTheActualAxis

open private smooth_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalTheSmoothPositiveInverseMetricDensityIsTheOnlyRegularChartCoefficient

private theorem weighted_derivative_memLp {U : Set V} (hU : IsOpen U)
    {a : V → ℝ} (ha : ContinuousOn a U) {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) (v : V) :
    MemLp (fun z => a z * fderiv ℝ f z v) 2 ((volume : Measure V).restrict U) := by
  let w := fun z => fderiv ℝ f z v
  have hw : Continuous w := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hwc : HasCompactSupport w := hc.fderiv_apply ℝ v
  have hws : tsupport w ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hcont : Continuous (fun z => a z * w z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact ((ha z hz).continuousAt (hU.mem_nhds hz)).mul hw.continuousAt
    · have hout : z ∈ (tsupport w)ᶜ := fun h => hz (hws h)
      have hnear : ∀ᶠ y in 𝓝 z, y ∉ tsupport w :=
        (isClosed_tsupport w).isOpen_compl.mem_nhds hout
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      exact hnear.mono fun y hy => by simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  exact (hcont.memLp_of_hasCompactSupport (μ := (volume : Measure V)) hwc.mul_left).restrict U

private theorem integrable_row {U : Set V} (hU : IsOpen U)
    {A : V → G4} (hA : ContDiffOn ℝ ∞ A U)
    {X : V → Fin 4 → ℝ}
    (hX : ∀ i, MemLp (fun z => X z i) 2 ((volume : Measure V).restrict U))
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) (j i : Fin 4) (v : V) :
    Integrable (fun z => A z j i * X z i * fderiv ℝ f z v)
      ((volume : Measure V).restrict U) := by
  have ha : ContinuousOn (fun z => A z j i) U :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp hA j) i).continuousOn
  refine ((hX i).integrable_mul (weighted_derivative_memLp hU ha hf hc hs v)).congr
    (Eventually.of_forall fun z => ?_)
  change X z i * (A z j i * fderiv ℝ f z v) = A z j i * X z i * fderiv ℝ f z v
  rw [← mul_assoc, mul_comm (X z i)]

theorem the_four_weak_scalar_rows_only_use_tests_outside_the_actual_axis :
  ∀ (x : V), ASDGeometry.normalProjection x = 0 → ∀ r : ℝ, 0 < r →
    let U := Metric.ball x r
    let Z := {z : V | ASDGeometry.normalProjection z = 0}
    ∀ (G : V → G4) (ρ : V → ℝ), ContDiffOn ℝ ∞ G U →
    (∀ z ∈ U, (G z).PosDef) → ContDiffOn ℝ ∞ ρ U → 0 < ρ x →
    ∀ X : V → Fin 4 → ℝ,
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (∫ z, ρ z * (∑ j, ∑ i, (G z)⁻¹ j i * X z i * d f j z) ∂μ) = 0) →
    ∃ a : ℝ, 0 < a ∧ a ≤ r ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (Metric.ball x a)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball x a)] X := by
  intro x hx r hr U Z G ρ hG hp hρ hρx X μ hX b d hw
  let A : V → G4 := fun z => ρ z • (G z)⁻¹
  have hA : ContDiffOn ℝ ∞ A U := hρ.smul (smooth_inverse hG hp)
  have hAx : (A x).PosDef := (hp x (Metric.mem_ball_self hr)).inv.smul hρx
  have hU : IsOpen U := Metric.isOpen_ball
  have htest : ∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0) := by
    intro f hf hc hs
    obtain ⟨hcurl, hdiv⟩ := hw f hf hc hs
    have hsub : tsupport f ⊆ U := fun _ h => (hs h).1
    refine ⟨fun i j => ⟨?_, hcurl i j⟩, ?_, ?_⟩
    · have hd : MemLp (d f j) 2 μ := by
        simpa only [one_mul] using
          (weighted_derivative_memLp hU (a := fun _ => 1) continuousOn_const hf hc hsub (b j))
      exact (hX i).integrable_mul hd
    · exact integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun i _ =>
        integrable_row hU hA hX hf hc hsub j i (b j)
    · change (∫ z, ∑ j, ∑ i, A z j i * X z i * d f j z ∂μ) = 0
      simpa only [A, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using hdiv
  obtain ⟨O, ho, hxo, _, H, hH, he⟩ :=
    OriginalPositiveSmoothDensityRemovesTheLastScalarFrameChoice.positive_smooth_density_removes_the_last_scalar_frame_choice
      x U Z hU (Metric.mem_ball_self hr) (Or.inr ⟨hx, rfl⟩) A X hA hX htest hAx
  obtain ⟨t, ht, hto⟩ := Metric.isOpen_iff.mp ho x hxo
  have hsub : Metric.ball x (min t r) ⊆ O :=
    (Metric.ball_subset_ball (min_le_left t r)).trans hto
  exact ⟨min t r, lt_min ht hr, min_le_right t r, H, fun i => (hH i).mono hsub,
    ae_restrict_of_ae_restrict_of_subset hsub he⟩

private theorem checkedExpected :
  ∀ (x : V), ASDGeometry.normalProjection x = 0 → ∀ r : ℝ, 0 < r →
    let U := Metric.ball x r
    let Z := {z : V | ASDGeometry.normalProjection z = 0}
    ∀ (G : V → G4) (ρ : V → ℝ), ContDiffOn ℝ ∞ G U →
    (∀ z ∈ U, (G z).PosDef) → ContDiffOn ℝ ∞ ρ U → 0 < ρ x →
    ∀ X : V → Fin 4 → ℝ,
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (∫ z, ρ z * (∑ j, ∑ i, (G z)⁻¹ j i * X z i * d f j z) ∂μ) = 0) →
    ∃ a : ℝ, 0 < a ∧ a ≤ r ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (Metric.ball x a)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball x a)] X := the_four_weak_scalar_rows_only_use_tests_outside_the_actual_axis

end KnotHolonomy.ProofExecution20261113.OriginalTheFourWeakScalarRowsOnlyUseTestsOutsideTheActualAxis
