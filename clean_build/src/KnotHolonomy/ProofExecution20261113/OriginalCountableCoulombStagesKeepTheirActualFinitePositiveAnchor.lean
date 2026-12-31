import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombChartsKeepTheirActualCommonStages

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombStagesKeepTheirActualFinitePositiveAnchor

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)

def ExpectedActualCountableCoulombStagesKeepTheirSameFinitePositiveAnchor : Prop :=
  ∀ (I : Type u) [Countable I],
    let K := Metric.closedBall (0 : E4) (3 / 16)
    let O := Metric.ball (0 : E4) (3 / 16)
    let P := Metric.closedBall (0 : E4) (1 / 8)
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
      (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (E Q C₃ C₆ Csec δ M : ℝ)
      (N₀ : ℕ) (s₀ : ℕ → NativeCoulombStage X)
      (N : I → ℕ) (stage : I → ℕ → NativeCoulombStage X)
      (χ : E4 → ℝ) (t₀ : ℕ → ℕ) (L₀ : NativeCoulombLimit K m),
    let stageAll := fun i : Option I => i.elim s₀ stage
    let startAll := fun i : Option I => i.elim N₀ N
    let t := fun n => t₀ n + N₀
    actualTraceGraph X tr →
    0 ≤ E → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ Csec → 0 ≤ δ → 0 ≤ M →
    NativeCoulombStageBounds basis K E 8 Q C₃ C₆ Csec δ M s₀ →
    (∀ i, NativeCoulombStageBounds basis K E 8 Q C₃ C₆ Csec δ M (stage i)) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    (∀ x ∈ P, χ x = 1 ∧
      ∀ j, fderiv ℝ χ x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis j) = 0) →
    StrictMono t₀ → NativeCoulombLimitOf O P basis (s₀ ∘ t₀) L₀ →
    ∃ (r : ℕ → ℕ) (start : Option I → ℕ) (L : Option I → NativeCoulombLimit K m),
      StrictMono r ∧ start none = 0 ∧
      L none = ⟨L₀.reps ∘ r, L₀.value, L₀.jet⟩ ∧
      (∀ i n, startAll i ≤ t (r (start i + n))) ∧
      (∀ i, NativeCoulombLimitOf O P basis
        (fun n => stageAll i (t (r (start i + n)) - startAll i)) (L i)) ∧
      NativeCoulombLimitOf O P basis (s₀ ∘ t₀ ∘ r) (L none)

open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalDelayedCoulombChartsKeepTheirActualCommonStages
  (the_actual_delayed_coulomb_charts_keep_their_same_common_stages)

set_option maxHeartbeats 2000000 in
theorem the_actual_countable_coulomb_stages_keep_their_same_finite_positive_anchor :
    ExpectedActualCountableCoulombStagesKeepTheirSameFinitePositiveAnchor.{u} := by
  intro I _ K O P m basis X tr E Q C₃ C₆ Csec δ M N₀ s₀ N stage χ t₀ L₀
    stageAll startAll t hTrace hE hQ hC₃ hC₆ hCsec hδ hM hBounds₀ hBounds
    hχ hχCompact hχSupport hχPlateau ht₀ hL₀
  have hWindows : IsCompact K ∧ IsOpen O ∧ O ⊆ K ∧ K ⊆ innerBall ∧
      IsCompact P ∧ P ⊆ O :=
    ⟨isCompact_closedBall _ _, Metric.isOpen_ball, Metric.ball_subset_closedBall,
      Metric.closedBall_subset_ball (by norm_num), isCompact_closedBall _ _,
      Metric.closedBall_subset_ball (by norm_num)⟩
  have hBoundsAll (i : Option I) :
      NativeCoulombStageBounds basis K E 8 Q C₃ C₆ Csec δ M (stageAll i) := by
    cases i with
    | none => exact hBounds₀
    | some i => exact hBounds i
  have ht : StrictMono t := fun _ _ hlt => Nat.add_lt_add_right (ht₀ hlt) N₀
  have hInitial : startAll none ≤ t 0 := Nat.le_add_left N₀ (t₀ 0)
  have hAnchorIndex : (fun n => stageAll none (t n - startAll none)) = s₀ ∘ t₀ := by
    funext n
    change s₀ (t₀ n + N₀ - N₀) = s₀ (t₀ n)
    rw [Nat.add_sub_cancel]
  have hAnchor : NativeCoulombLimitOf O P basis
      (fun n => stageAll none (t n - startAll none)) L₀ := by
    rw [hAnchorIndex]
    exact hL₀
  obtain ⟨r, start, L, hr, hStart, hAnchorValue, hAllStages, hAllLimits⟩ :=
    the_actual_delayed_coulomb_charts_keep_their_same_common_stages.{u}
      (Option I) (fun _ => K) (fun _ => O) (fun _ => P) (fun _ => hWindows)
      m basis X tr (fun _ => E) (fun _ => 8) (fun _ => Q) (fun _ => C₃)
      (fun _ => C₆) (fun _ => Csec) (fun _ => δ) (fun _ => M) startAll stageAll (fun _ => χ)
      hTrace (fun _ => ⟨hE, by norm_num, hQ, hC₃, hC₆, hCsec, hδ, hM⟩)
      hBoundsAll (fun _ => ⟨hχ, hχCompact, hχSupport, hχPlateau⟩)
      t none L₀ ht hInitial hAnchor
  refine ⟨r, start, L, hr, hStart, hAnchorValue, hAllStages, hAllLimits, ?_⟩
  have hAnchorReindex :
      (fun n => stageAll none (t (r (start none + n)) - startAll none)) = s₀ ∘ t₀ ∘ r := by
    rw [hStart]
    simp only [Nat.zero_add]
    exact congrArg (fun stageAt => stageAt ∘ r) hAnchorIndex
  rw [← hAnchorReindex]
  exact hAllLimits none

end KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombStagesKeepTheirActualFinitePositiveAnchor

