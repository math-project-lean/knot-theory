import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartBelowOneBubbleHasAnAtomFreeLimit
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal NNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open KnotHolonomy.ProofExecution20261113.OriginalMaximalPhysicalClockHasItsFiniteSeparatorTree
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartBelowOneBubbleHasAnAtomFreeLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalChartCutoffsDeliverEverySubsequenceAndEveryRegion

theorem the_actual_chart_density_supplies_all_padded_measures_and_every_subsequence :
  ∀ (m : ℕ) (_basis : OrthonormalBasis (Fin m) ℝ V)
    (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M E₀ R : ℝ) (source : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let W := Metric.closedBall x₀ R
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    g x₀ = 1 → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 < R → W ⊆ U →
    E₀ < 4 * Real.pi^2 →
    ∃ pad : ℕ → FiniteMeasure E4,
      (∀ n, (pad n : Measure E4) =
        ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (source n) x))).restrict W) ∧
      (∀ (n : ℕ) (s : Set E4), MeasurableSet s → s ⊆ W →
        (pad n : Measure E4) s = ENNReal.ofReal (∫ x in s, raw n x)) ∧
      ∀ f : ℕ → ℕ, ∃ (h : ℕ → ℕ) (L : FiniteMeasure E4),
        StrictMono h ∧ Tendsto (pad ∘ f ∘ h) atTop (𝓝 L) ∧ (L : Measure E4) {x₀} = 0 := by
  classical
  intro m basis x₀ K₀ O U θ g A J M E₀ R source raw e W
    hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
    hE₀ hbudget hR hW hsmall
  obtain ⟨hint, heq, hnonneg, _⟩ :=
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J source
      hK₀ hU (hUO.trans hOK) hθ hθK hθU hgc hgp hweak hA
  let μ : ℕ → Measure E4 := fun n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (source n) x))
  have hread (n : ℕ) (s : Set E4) (hs : MeasurableSet s) :
      μ n s = ENNReal.ofReal (∫ x in s, e (source n) x) := by
    unfold μ
    rw [withDensity_apply _ hs]
    have hI : Integrable (e (source n)) ((volume : Measure E4).restrict s) :=
      (hint n).1.restrict
    exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (hnonneg n))).symm
  have hfin (n : ℕ) : IsFiniteMeasure (μ n) := by
    constructor
    rw [hread n Set.univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  let phys : ℕ → FiniteMeasure E4 := fun n => ⟨μ n, hfin n⟩
  let pad : ℕ → FiniteMeasure E4 := fun n => ⟨(phys n : Measure E4).restrict W, inferInstance⟩
  refine ⟨pad, fun _ => rfl, ?_, ?_⟩
  · intro n s hs hsW
    change (μ n).restrict W s = _
    rw [Measure.restrict_apply hs, Set.inter_eq_self_of_subset_left hsW, hread n s hs]
    have hsEq : EqOn (e (source n)) (raw n) s :=
      fun _ hx => heq n (hW (hsW hx))
    rw [setIntegral_congr_fun hs hsEq]
  · intro f
    obtain ⟨h, L, hh, hlim, _, hzero⟩ :=
      the_original_weak_chart_below_one_full_bubble_has_no_central_atom_in_a_limit
        m basis x₀ K₀ O U θ g A J M E₀ R (source ∘ f) (phys ∘ f)
        hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
        hE₀ (fun n => hbudget (f n)) hR hW (fun _ => rfl) hsmall
    exact ⟨h, L, hh, hlim, hzero⟩

end KnotHolonomy.ProofExecution20261113.OriginalChartCutoffsDeliverEverySubsequenceAndEveryRegion
