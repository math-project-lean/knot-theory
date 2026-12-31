import KnotHolonomy.ProofExecution20261113.OriginalMaximalPhysicalClockHasItsFiniteSeparatorTree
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

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartBelowOneBubbleHasAnAtomFreeLimit

theorem the_original_weak_chart_below_one_full_bubble_has_no_central_atom_in_a_limit :
  ∀ (m : ℕ) (_basis : OrthonormalBasis (Fin m) ℝ V)
    (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M E₀ R : ℝ) (source : ℕ → ℕ) (phys : ℕ → FiniteMeasure E4),
    let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let W := Metric.closedBall x₀ R
    let pad : ℕ → FiniteMeasure E4 := fun n => ⟨(phys n : Measure E4).restrict W, inferInstance⟩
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
    (∀ n, (phys n : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (e (source n) x))) →
    E₀ < 4 * Real.pi^2 →
    ∃ (clock : ℕ → ℕ) (Λ : FiniteMeasure E4),
      StrictMono clock ∧ Tendsto (pad ∘ clock) atTop (𝓝 Λ) ∧
      (Λ : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ ∧ (Λ : Measure E4) {x₀} = 0 := by
  classical
  intro m basis x₀ K₀ O U θ g A J M E₀ R source phys raw e W pad
    hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
    hE₀ hbudget hR hW hphys hsmall
  obtain ⟨clock, a, Λ, n, c, i, ν, k, hclock, hlim, hmax, _, _, u, forest, z, _, hzero, _⟩ :=
    the_same_maximal_physical_clock_has_its_finite_tree_and_all_its_atom_free_open_edges
      m basis x₀ K₀ O U θ g A J M E₀ R source phys hK₀ hO hU hUO hOK hx₀ hθ hθK hθU
      hg₀ hgm hgc hgs hgp hweak hA hM hforce hE₀ hbudget hR hW hphys
  obtain ⟨hint, _, hnonneg, hcut⟩ :=
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J source
      hK₀ hU (hUO.trans hOK) hθ hθK hθU hgc hgp hweak hA
  have hpad (j : ℕ) : (pad j : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ := by
    calc
      (pad j : Measure E4) Set.univ ≤ (phys j : Measure E4) Set.univ := by
        change ((phys j : Measure E4).restrict W) Set.univ ≤ _
        exact Measure.restrict_le_self _
      _ = ENNReal.ofReal (∫ x, e (source j) x) := by
        rw [hphys j, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (ofReal_integral_eq_lintegral_ofReal (hint j).1
          (Eventually.of_forall (hnonneg j))).symm
      _ ≤ ENNReal.ofReal E₀ := ENNReal.ofReal_le_ofReal ((hcut j).trans (hbudget j))
  have hTotal : (Λ : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ := by
    by_contra! hgt
    obtain ⟨j, hj⟩ := (d231_finite_open_eventual_lower hlim isOpen_univ hgt).exists
    exact (not_lt_of_ge (hpad (clock j))) hj
  refine ⟨clock, Λ, hclock, hlim, hTotal, hzero ?_⟩
  by_contra hn
  have hpos : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  apply (not_le_of_gt hsmall)
  calc
    4 * Real.pi ^ 2 ≤ (4 * Real.pi ^ 2) * (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) hpos
    _ ≤ _ := hmax.2.2.2.1
    _ ≤ ((Λ : Measure E4) {x₀}).toReal := hmax.2.2.2.2.1
    _ ≤ (ENNReal.ofReal E₀).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono (Set.subset_univ _)).trans hTotal)
    _ = E₀ := ENNReal.toReal_ofReal hE₀

end KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartBelowOneBubbleHasAnAtomFreeLimit
