import KnotHolonomy.ProofExecution20261113.OriginalOneContinuousReflectedJetTowerRecoversAllClassicalOrders

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
local notation "C" => EuclideanSpace ℝ (Fin 3 × Fin 4)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

open OriginalOneContinuousReflectedJetTowerRecoversAllClassicalOrders

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow

theorem the_reflected_zero_word_is_one_smooth_representative_on_a_single_window :
  ∀ t : ℝ, 0 < t → ∀ Y : E4 → C,
    let O := Metric.ball (0 : E4) (3 * t)
    let L := Metric.closedBall (0 : E4) t
    let μ := Flat O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ,
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[μ.restrict L] Y)) →
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∃ f : E4 → C, (f =ᵐ[Flat V] Y) ∧ ContDiffOn ℝ ∞ f V ∧
        (∀ g : E4 → C, ContinuousOn g V → (g =ᵐ[Flat V] Y) → Set.EqOn g f V) := by
  intro t ht Y O L μ h
  obtain ⟨s, hs, hst, horders⟩ :=
    one_continuous_reflected_jet_tower_recovers_all_classical_orders t ht Y h
  let V := Metric.ball (0 : E4) s
  have hV : IsOpen V := Metric.isOpen_ball
  obtain ⟨f, hf, hf₀⟩ := horders 0
  have huniq : ∀ g : E4 → C, ContinuousOn g V → (g =ᵐ[Flat V] Y) → Set.EqOn g f V := by
    intro g hg he
    exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4))
      (he.trans hf.symm) hV hg hf₀.continuousOn
  refine ⟨s, hs, hst, f, hf, contDiffOn_infty.mpr ?_, huniq⟩
  intro k
  obtain ⟨g, hg, hgk⟩ := horders k
  exact hgk.congr (huniq g hgk.continuousOn hg).symm

private theorem checkedExpected :
  ∀ t : ℝ, 0 < t → ∀ Y : E4 → C,
    let O := Metric.ball (0 : E4) (3 * t)
    let L := Metric.closedBall (0 : E4) t
    let μ := Flat O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ,
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[μ.restrict L] Y)) →
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∃ f : E4 → C, (f =ᵐ[Flat V] Y) ∧ ContDiffOn ℝ ∞ f V ∧
        (∀ g : E4 → C, ContinuousOn g V → (g =ᵐ[Flat V] Y) → Set.EqOn g f V) := the_reflected_zero_word_is_one_smooth_representative_on_a_single_window

end KnotHolonomy.ProofExecution20261113.OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow
