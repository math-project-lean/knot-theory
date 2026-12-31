import KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts

noncomputable section

open Set Filter MeasureTheory Finset
open scoped Classical _root_.Topology ENNReal NNReal BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover

open OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts (BufferedOriginalResidualCover)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ExpectedWholeB2622 : Prop :=
  ∀ (μ : ℕ → Measure E4) (ι κ : ℕ → ℕ) (p : ℕ → E4) (s : ℕ → ℝ)
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (T : Finset E4) (δ ε : ℝ),
    let c := Real.exp 1
    let H : Set E4 := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
    let Kwin : Set E4 := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
    let norm := fun n (z : E4) => (s n)⁻¹ • (z - p n)
    let aff := fun n (z : E4) => p n + s n • z
    let stage := fun n => (m (κ n) : Measure E4)
    let physical := fun n => μ (ι (κ n))
    StrictMono ι → StrictMono κ → (∀ n, 0 < s n) → 0 < δ → 0 < ε →
    (∀ n, (m n : Measure E4) = (Measure.map (norm n) (μ (ι n))).restrict Kwin) →
    (∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure E4) {x}) →
    (∀ x ∈ H, x ∉ T → ∃ r > 0,
      Metric.closedBall x r ⊆ interior Kwin ∧
      (L : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop, stage n (Metric.closedBall x r) < ENNReal.ofReal δ) →
    StrictMono (ι ∘ κ) ∧
    ∃ (rAtom oldRadius : E4 → ℝ) (old : Finset E4),
      let residual := H \ ⋃ x ∈ T, Metric.ball x (rAtom x)
      (∀ x ∈ T, 0 < rAtom x ∧ rAtom x < ε ∧ Metric.closedBall x (rAtom x) ⊆ interior Kwin ∧
        (L : Measure E4) {x} ≤ (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ∧
        (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ≤
          (L : Measure E4) {x} + ENNReal.ofReal ε) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (Metric.closedBall x (rAtom x)) (Metric.closedBall y (rAtom y))) ∧
      (L : Measure E4) H = (L : Measure E4) residual +
        ∑ x ∈ T, (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ∧
      IsCompact residual ∧
      (∀ y ∈ old, y ∈ residual ∧ 0 < oldRadius y ∧ oldRadius y < ε ∧
        Metric.closedBall y (oldRadius y) ⊆ interior Kwin ∧
        Disjoint (Metric.closedBall y (oldRadius y)) (↑T : Set E4) ∧
        (L : Measure E4) (Metric.closedBall y (oldRadius y)) < ENNReal.ofReal δ) ∧
      residual ⊆ ⋃ y ∈ old, Metric.ball y (oldRadius y) ∧
      (∀ᶠ n in atTop, ∀ y ∈ old, stage n (Metric.closedBall y (oldRadius y)) < ENNReal.ofReal δ) ∧
      (∀ n y, y ∈ old →
        0 < s (κ n) * oldRadius y ∧
        norm (κ n) ⁻¹' Metric.closedBall y (oldRadius y) =
          Metric.closedBall (aff (κ n) y) (s (κ n) * oldRadius y) ∧
        stage n (Metric.closedBall y (oldRadius y)) =
          physical n (Metric.closedBall (aff (κ n) y) (s (κ n) * oldRadius y))) ∧
      BufferedOriginalResidualCover residual Kwin old oldRadius (L : Measure E4)
        stage physical (p ∘ κ) (s ∘ κ) δ ε

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover


namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover

open private d192_exact_shell d192_small_disjoint_atom_excisions d192_residual_finite_same_ball_cover
  d192_exact_limiting_mass_split d192_original_physical_closed_ball from
    KnotHolonomy.ProofExecution20261113.OriginalSeparatorAtomsAndResidualHaveTheirActualPhysicalBallCover
open private d193_buffered_from_actual_old_cover from
    KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts

theorem the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover :
    ExpectedWholeB2622 := by
  intro μ ι κ p s m L T δ ε c H Kwin norm aff stage physical hι hκ hs hδ hε hM hT hNonatom
  obtain ⟨hH, hHI⟩ := d192_exact_shell c (Real.exp_pos _)
  obtain ⟨rAtom, hAtom, hDisjoint⟩ :=
    d192_small_disjoint_atom_excisions L H Kwin T ε hε hHI (fun x hx => ((hT x).1 hx).1)
  obtain ⟨oldRadius, old, hResidual, hGood, hCover, hEventually⟩ :=
    d192_residual_finite_same_ball_cover L (m ∘ κ) H Kwin T rAtom ε δ hε hH
      (fun x hx => (hAtom x hx).1) hNonatom
  let residual := H \ ⋃ x ∈ T, Metric.ball x (rAtom x)
  have hSplit : (L : Measure E4) H =
      (L : Measure E4) residual + ∑ x ∈ T, (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) :=
    d192_exact_limiting_mass_split L H T rAtom hH.isClosed.measurableSet hDisjoint
  refine ⟨hι.comp hκ, rAtom, oldRadius, old, hAtom, hDisjoint, hSplit, hResidual, hGood,
    hCover, hEventually, ?_, ?_⟩
  · intro n y hy
    obtain ⟨_, hRadius, _, hIn, _, _⟩ := hGood y hy
    have hScale : 0 < s (κ n) := hs (κ n)
    obtain ⟨hPre, hMap⟩ :=
      d192_original_physical_closed_ball (physical n) (p (κ n)) y (s (κ n)) (oldRadius y) hScale
    have hMeasure : stage n (Metric.closedBall y (oldRadius y)) =
        physical n (Metric.closedBall (aff (κ n) y) (s (κ n) * oldRadius y)) := by
      change (m (κ n) : Measure E4) (Metric.closedBall y (oldRadius y)) = _
      rw [hM (κ n), Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
        Set.inter_eq_left.mpr (hIn.trans interior_subset)]
      exact hMap
    exact ⟨mul_pos hScale hRadius, hPre, hMeasure⟩
  · refine d193_buffered_from_actual_old_cover residual Kwin old oldRadius (L : Measure E4)
      stage physical (p ∘ κ) (s ∘ κ) δ ε hResidual hδ hε ?_ hCover hEventually
      (fun n => hs (κ n)) (fun n => hM (κ n))
    intro y hy
    obtain ⟨_, _, _, hIn, _, hSmall⟩ := hGood y hy
    exact ⟨hIn, hSmall⟩

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover
