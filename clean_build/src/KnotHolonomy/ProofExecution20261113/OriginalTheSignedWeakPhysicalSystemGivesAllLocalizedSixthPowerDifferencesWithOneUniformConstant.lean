import KnotHolonomy.ProofExecution20261113.OriginalTheSameTranslatedWeakPrincipalRowsHaveAUniformSixthPowerMajorantOnThePhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneInteriorCutoffGivesAllActualDifferenceRowsAndTheirNormalizedWeakGraphs
import KnotHolonomy.ProofExecution20261113.OriginalBothSignedMetricSystemsGiveTheirSameWeakSixthPowerGradientEstimateOnTheSupport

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
open OriginalTheSameTranslatedWeakPrincipalRowsHaveAUniformSixthPowerMajorantOnThePhysicalWindow
open OriginalOneInteriorCutoffGivesAllActualDifferenceRowsAndTheirNormalizedWeakGraphs
open OriginalBothSignedMetricSystemsGiveTheirSameWeakSixthPowerGradientEstimateOnTheSupport
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 85000000
set_option maxRecDepth 35000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedWeakPhysicalSystemGivesAllLocalizedSixthPowerDifferencesWithOneUniformConstant

/-- Compare both coefficients on the same closed ball. The displacement
costs at most t, including for the zero translation. -/
private theorem coefficient_budget
    {g : E4 → G4} {ε : ℝ} {Q S : Set E4} {h : E4} {t R L : ℝ}
    (hR : 0 < R) (hs : S ⊆ Q) (hh : ∀ x ∈ S, x + h ∈ Q)
    (ht : ‖h‖ ≤ t)
    (hb : ∀ k j i, ∀ x ∈ Q,
      |signedRaw (g x) ε k j i| ≤ R ∧
      ∀ y ∈ Q, |signedRaw (g x) ε k j i - signedRaw (g y) ε k j i| ≤
        R * ‖x - y‖) :
    ∀ x ∈ S, ∀ k j i, |signedRaw (g (x + h)) ε k j i| ≤ max L R ∧
      |signedRaw (g (x + h)) ε k j i - signedRaw (g x) ε k j i| ≤ max L R * t := by
  intro x hx k j i
  obtain ⟨hsize, hlip⟩ := hb k j i (x + h) (hh x hx)
  refine ⟨hsize.trans (le_max_right _ _), ?_⟩
  have he : x + h - x = h := by rw [add_comm, add_sub_cancel_right]
  calc
    _ ≤ R * ‖x + h - x‖ := hlip x (hs hx)
    _ = R * ‖h‖ := by rw [he]
    _ ≤ max L R * t :=
      mul_le_mul (le_max_right _ _) ht (norm_nonneg _)
        (hR.le.trans (le_max_right _ _))

/-- The coefficient field is read at the translated point, even though
the support condition and the test functions refer to the original point. -/
private theorem translated_metric_on_active_rows
    {χ : E4 → ℝ} {Ω : Set E4} {h : E4} {g : E4 → G4} {η : ℝ}
    (hshift : ∀ x ∈ tsupport χ, x + h ∈ Ω)
    (hclose : ∀ x ∈ Ω, ‖g x - 1‖ ≤ η)
    (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure E4),
      (∀ j i, s * (coordinateDerivative χ j x * (u i (x + h) - u i x) +
        χ x * (J j i (x + h) - J j i x)) = 0) ∨ ‖g (x + h) - 1‖ ≤ η := by
  refine Eventually.of_forall ?_
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact Or.inr (hclose _ (hshift x hx))
  left
  intro j i
  have hz : χ x = 0 := by
    by_contra hn
    exact hx (subset_tsupport χ hn)
  have hd : coordinateDerivative χ j x = 0 := by
    have hsub : tsupport (coordinateDerivative χ j) ⊆ tsupport χ :=
      tsupport_fderiv_apply_subset ℝ (f := χ) (S4StereographicMetric.basis j)
    by_contra hn
    exact hx (hsub (subset_tsupport _ hn))
  simp only [hd, hz, zero_mul, add_zero, mul_zero]

/-- Scale the majorant by the absolute value of the scale, while the
two actual rows are both multiplied by the signed scalar. -/
private theorem scale_majorant
    {A : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {v : Fin 4 → E4 → ℝ} {K : Fin 4 → Fin 4 → E4 → ℝ}
    {F : E4 → ℝ} {B t : ℝ} (s : ℝ)
    (hF : MemLp F 6 volume)
    (hb : (eLpNorm F 6 volume).toReal ≤ B * t)
    (hbound : ∀ᵐ x ∂volume, ∀ k, |v k x| ≤ F x ∧
      |∑ j, ∑ i, A x k j i * K j i x| ≤ F x) :
    ∃ H : E4 → ℝ, MemLp H 6 volume ∧
      (eLpNorm H 6 volume).toReal ≤ B * (|s| * t) ∧
      (∀ᵐ x ∂volume, ∀ k, |s * v k x| ≤ H x) ∧
      (∀ᵐ x ∂volume, ∀ k,
        |∑ j, ∑ i, A x k j i * (s * K j i x)| ≤ H x) := by
  refine ⟨|s| • F, hF.const_mul |s|, ?_, ?_, ?_⟩
  · rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ |s| * (B * t) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = B * (|s| * t) := by ring
  · filter_upwards [hbound] with x hx
    intro k
    rw [abs_mul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx k).1 (abs_nonneg _)
  · filter_upwards [hbound] with x hx
    intro k
    have he : (∑ j, ∑ i, A x k j i * (s * K j i x)) =
        s * (∑ j, ∑ i, A x k j i * K j i x) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [he, abs_mul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx k).2 (abs_nonneg _)

private theorem one_column_bound
    {w : Fin 4 → E4 → ℝ} {D : Fin 4 → Fin 4 → E4 → ℝ}
    {H : E4 → ℝ} {B C r : ℝ} (hC : 0 < C)
    (hw : ∀ i, MemLp (w i) 6 volume)
    (hH : MemLp H 6 volume)
    (hb : (eLpNorm H 6 volume).toReal ≤ B * r)
    (hval : ∀ᵐ x ∂volume, ∀ k, |w k x| ≤ H x)
    (hgrad : (∑ j, ∑ i, (eLpNorm (D j i) 6 volume).toReal) ≤
      C * (eLpNorm H 6 volume).toReal) (i : Fin 4) :
    (eLpNorm (w i) 6 volume).toReal + (∑ j, (eLpNorm (D j i) 6 volume).toReal) ≤
      ((1 + C) * B) * r := by
  have hnorm : eLpNorm (w i) 6 volume ≤ eLpNorm H 6 volume := by
    apply eLpNorm_mono_ae_real (hw i).aestronglyMeasurable
    filter_upwards [hval] with x hx
    rw [Real.norm_eq_abs]
    exact hx i
  have hcol : (∑ j, (eLpNorm (D j i) 6 volume).toReal) ≤
      ∑ j, ∑ k, (eLpNorm (D j k) 6 volume).toReal := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (f := fun k => (eLpNorm (D j k) 6 volume).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  calc
    _ ≤ (eLpNorm H 6 volume).toReal + C * (eLpNorm H 6 volume).toReal :=
      add_le_add (ENNReal.toReal_mono hH.eLpNorm_ne_top hnorm) (hcol.trans hgrad)
    _ = (1 + C) * (eLpNorm H 6 volume).toReal := by ring
    _ ≤ (1 + C) * (B * r) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((1 + C) * B) * r := by ring

theorem the_same_actual_signed_equation_supplies_the_global_sixth_power_bound_for_all_localized_differences :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∃ η : ℝ, 0 < η ∧
    ∀ (a : E4) (d L : ℝ), 0 < d → 0 ≤ L →
      let Ω := Metric.ball a (5*d)
      let Q := Metric.closedBall a (5*d)
      let O := Metric.ball a (3*d)
      let μ : Measure E4 := volume
      ∀ g : E4 → G4, ContDiffOn ℝ ∞ g Q → (∀ x ∈ Q, (g x).PosDef) →
        (∀ x ∈ Ω, ‖g x - 1‖ ≤ η) →
      ∃ C : ℝ, 0 < C ∧
      ∀ (u f : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
        (∀ i, MemLp (u i) 6 (μ.restrict Ω)) →
        (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧
          (eLpNorm (J j i) 6 (μ.restrict Ω)).toReal ≤ L ∧
          lebesgueWeakJet Ω (u i) (J j i) j) →
        (∀ᵐ x ∂μ.restrict Ω, ∀ k,
          (∑ j, ∑ i, signedRaw (g x) ε k j i * J j i x) = f k x) →
        ∀ (h : E4) (t : ℝ), ‖h‖ ≤ d → ‖h‖ ≤ t →
        (∀ x ∈ Metric.ball a (4*d), ∀ i,
          |u i (x + h) - u i x| ≤ L * t ∧ |f i (x + h) - f i x| ≤ L * t) →
        ∀ (s : ℝ) (i : Fin 4), ∃ (v : E4 → ℝ) (K : Fin 4 → E4 → ℝ),
          MemLp v 6 μ ∧ (∀ j, MemLp (K j) 6 μ ∧ lebesgueWeakJet Set.univ v (K j) j) ∧
          (∀ x ∈ O, v x = s * (u i (x + h) - u i x) ∧
            ∀ j, K j x = s * (J j i (x + h) - J j i x)) ∧
          (eLpNorm v 6 μ).toReal + (∑ j, (eLpNorm (K j) 6 μ).toReal) ≤ C * (|s| * t) := by
  intro ε hε
  have hsigned :=
    each_actual_sign_gives_a_weak_gradient_estimate_from_the_whole_row_majorant_and_local_coefficient_bounds
      ε hε
  dsimp only at hsigned
  obtain ⟨⟨η, P, hη, hP, hestimate⟩, hcoeff⟩ := hsigned
  refine ⟨η, hη, ?_⟩
  intro a d L hd hl
  dsimp only
  intro g hg hpos hclose
  let Ω := Metric.ball a (5*d)
  let Q := Metric.closedBall a (5*d)
  have hΩQ : Ω ⊆ Q := Metric.ball_subset_closedBall
  have hk : IsCompact Q := isCompact_closedBall _ _
  have hconv : Convex ℝ Q := convex_closedBall _ _
  obtain ⟨R, hR, hLip⟩ := (hcoeff Q g hg hpos).2 Q hk (Set.Subset.rfl) hconv
  obtain ⟨χ, hχ, hc, hs, _, hcut⟩ :=
    one_buffer_cutoff_gives_the_real_sixth_power_graph_for_every_translation_and_every_scale
      a d hd
  have hsΩ : tsupport χ ⊆ Ω := by
    refine hs.trans (Metric.ball_subset_ball ?_)
    linarith only [hd]
  have hmax : 0 ≤ max L R := hl.trans (le_max_left _ _)
  obtain ⟨B, hB, hmajor⟩ :=
    one_sixth_power_envelope_bounds_the_cutoff_values_and_all_translated_principal_rows
      χ hχ hc (max L R) hmax
  refine ⟨(1 + P) * B, by positivity, ?_⟩
  intro u f J hu hJ heq h t hsmall ht hdiff s i
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hshift : ∀ x ∈ tsupport χ, x + h ∈ Ω := (hcut h hsmall).1
  have hcoef := coefficient_budget (g := g) (ε := ε) (L := L) hR
    (hsΩ.trans hΩQ) (fun x hx => hΩQ (hshift x hx)) ht hLip
  have hjet : ∀ j k, MemLp (J j k) 6 (volume.restrict Ω) ∧
      (eLpNorm (J j k) 6 (volume.restrict Ω)).toReal ≤ max L R :=
    fun j k => ⟨(hJ j k).1, (hJ j k).2.1.trans (le_max_left _ _)⟩
  have hdata : ∀ x ∈ tsupport χ, ∀ k,
      |u k (x + h) - u k x| ≤ max L R * t ∧
      |f k (x + h) - f k x| ≤ max L R * t := by
    intro x hx k
    have hb : L * t ≤ max L R * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
    exact ⟨(hdiff x (hs hx) k).1.trans hb, (hdiff x (hs hx) k).2.trans hb⟩
  let A := fun (x : E4) (k j l : Fin 4) => signedRaw (g x) ε k j l
  obtain ⟨F, hF, hb, hdom⟩ :=
    hmajor Ω Metric.isOpen_ball A u f J h t hsΩ hshift ht hjet heq hcoef hdata
  let v := fun (k : Fin 4) (x : E4) => χ x * (u k (x + h) - u k x)
  let K := fun (j k : Fin 4) (x : E4) =>
    coordinateDerivative χ j x * (u k (x + h) - u k x) +
      χ x * (J j k (x + h) - J j k x)
  let w := fun (k : Fin 4) (x : E4) => s * v k x
  let D := fun (j k : Fin 4) (x : E4) => s * K j k x
  obtain ⟨hw, hD, htest, hinterior⟩ :=
    (hcut h hsmall).2 u J hu (fun j k => ⟨(hJ j k).1, (hJ j k).2.2⟩) s
  obtain ⟨H, hH, hscale, hval, hrow⟩ :=
    scale_majorant (A := fun x => A (x + h)) (v := v) (K := K) s hF hb hdom
  have hactive := translated_metric_on_active_rows hshift hclose u J s
  have hgrad := hestimate w D (fun k => (hw k).1)
    (fun j k => ⟨(hD j k).1, (hD j k).2.1⟩)
    htest (fun x => g (x + h)) H hH hactive hrow
  exact ⟨w i, fun j => D j i, (hw i).2, fun j => (hD j i).2,
    fun x hx => hinterior x hx i,
    one_column_bound (w := w) (D := D) hP (fun k => (hw k).2) hH hscale hval hgrad i⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedWeakPhysicalSystemGivesAllLocalizedSixthPowerDifferencesWithOneUniformConstant
