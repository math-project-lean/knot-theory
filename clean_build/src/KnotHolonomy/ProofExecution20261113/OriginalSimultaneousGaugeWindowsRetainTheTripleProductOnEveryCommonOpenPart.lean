import KnotHolonomy.ProofExecution20261113.OriginalTripleGaugeWindowsKeepTheActualMatrixTransportInTheLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
private abbrev tripleOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] tripleOperatorGroup
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle
set_option maxHeartbeats 26000000
open OriginalTripleGaugeWindowsKeepTheActualMatrixTransportInTheLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalSimultaneousGaugeWindowsRetainTheTripleProductOnEveryCommonOpenPart

universe u

private theorem local_ball_for_both_charts
    {W K K' : Set E4} (F : OpenPartialHomeomorph E4 E4)
    (hW : IsOpen W) (hK : W ⊆ K) (hSource : K ⊆ F.source)
    (hImage : F '' W ⊆ K') {x : E4} (hx : x ∈ W) :
    ∃ B : Set E4, x ∈ B ∧ IsOpen B ∧ B ⊆ W ∧
      closure B ⊆ F.source ∧ F '' closure B ⊆ K' := by
  obtain ⟨r, hr, hrW⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hx)
  have hClosed : closure (Metric.ball x r) ⊆ W :=
    Metric.closure_ball_subset_closedBall.trans hrW
  refine ⟨Metric.ball x r, Metric.mem_ball_self hr, Metric.isOpen_ball,
    subset_closure.trans hClosed, ?_, ?_⟩
  · exact hClosed.trans (hK.trans hSource)
  · exact (Set.image_mono hClosed).trans hImage

/-- Replacing the two gauge sequences preserves the previously chosen
representatives, including the given derivative rows. -/
private theorem identify_window_sequences
    {K : Set E4} (F : E4 → E4) (Ψ : E4 → SU2 → SU2)
    {U Z U' Z' : ℕ → E4 → SU2}
    {D : ℕ → Fin 4 → E4 → Matrix2} {L : OverlapWindowLimit K}
    (hU : U = U') (hZ : Z = Z')
    (hL : OverlapWindowLimitOf
      (fun n => overlapGaugeValue (U' n) (fun x => Ψ x (Z' n (F x)))) D L) :
    OverlapWindowLimitOf
      (fun n => overlapGaugeValue (U n) (fun x => Ψ x (Z n (F x)))) D L := by
  rw [hU, hZ]
  exact hL

/-- Restrict only the two almost everywhere relations. The three matrix
actions are supplied at the respective points by the window inclusions. -/
private theorem restrict_chart_composition
    {I : Type u} (O : I → Set E4)
    (F : I → OpenPartialHomeomorph E4 E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V)
    (T : I → E4 → Matrix2 →L[ℝ] Matrix2)
    (Ψ : I → E4 → SU2 → SU2)
    (i j k : I) {B W : Set E4}
    (hB : IsOpen B) (hBW : B ⊆ W)
    (hi : B ⊆ O i) (hj : F i '' B ⊆ O j) (hk : B ⊆ O k)
    (hT : ∀ a, ContDiffOn ℝ ∞ (T a) (F a).source ∧
      (∀ x v, T a x (matrixRead v) = matrixRead (τ a x v)) ∧
      ∀ x ∈ O a, (∀ w : SU2, T a x (w : Matrix2) = (Ψ a x w : Matrix2)) ∧
        ∀ M N : Matrix2, T a x (M * N) = T a x M * T a x N)
    (hcomp : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      F j (F i x) = F k x ∧ ∀ v, τ i x (τ j (F i x) v) = τ k x v) :
    let acts := fun (a : I) (y : E4) =>
      (∀ v, T a y (matrixRead v) = matrixRead (τ a y v)) ∧
      (∀ w : SU2, T a y (w : Matrix2) = (Ψ a y w : Matrix2)) ∧
      ∀ M N : Matrix2, T a y (M * N) = T a y M * T a y N
    ∀ᵐ x ∂(volume : Measure E4).restrict B,
      F j (F i x) = F k x ∧ (∀ v, τ i x (τ j (F i x) v) = τ k x v) ∧
      acts i x ∧ acts j (F i x) ∧ acts k x := by
  intro acts
  have atPoint (a : I) (y : E4) (hy : y ∈ O a) : acts a y :=
    ⟨(hT a).2.1 y, (hT a).2.2 y hy⟩
  have restricted := ae_restrict_of_ae_restrict_of_subset hBW hcomp
  filter_upwards [restricted, ae_restrict_mem hB.measurableSet] with x h hx
  have hmiddle : F i x ∈ O j := hj ⟨x, hx, rfl⟩
  exact ⟨h.1, h.2, atPoint i x (hi hx), atPoint j (F i x) hmiddle,
    atPoint k x (hk hx)⟩

theorem all_three_edges_of_the_selected_family_agree_on_every_open_part_even_without_a_closed_image_assumption :
  ∀ {I : Type u} (O K : I → Set E4) (F : I → OpenPartialHomeomorph E4 E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V) (T : I → E4 → Matrix2 →L[ℝ] Matrix2)
    (Ψ : I → E4 → SU2 → SU2) (U Z : I → ℕ → E4 → SU2)
    (D : I → ℕ → Fin 4 → E4 → Matrix2) (L : ∀ i, OverlapWindowLimit (K i)),
    let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (Z i n (F i x)))
    (∀ i, IsCompact (K i) ∧ K i ⊆ O i ∧ O i ⊆ Ball ∧ O i ⊆ (F i).source ∧
      ContDiffOn ℝ ∞ (F i) (F i).source ∧ ContDiffOn ℝ ∞ (F i).symm (F i).target) →
    (∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
      (∀ x v, T i x (matrixRead v) = matrixRead (τ i x v)) ∧
      ∀ x ∈ O i, (∀ w : SU2, T i x (w : Matrix2) = (Ψ i x w : Matrix2)) ∧
        ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N) →
    (∀ i, OverlapWindowLimitOf (h i) (D i) (L i)) →
    ∀ (i j k : I) (W : Set E4),
      U i = U k → Z i = U j → Z j = Z k →
      IsOpen W → W ⊆ K i → F i '' W ⊆ K j → W ⊆ K k →
      (∀ᵐ x ∂(volume : Measure E4).restrict W,
        F j (F i x) = F k x ∧ ∀ v, τ i x (τ j (F i x) v) = τ k x v) →
      (∀ n x, x ∈ W → onAmbient ((L i).rep n) x * T i x (onAmbient ((L j).rep n) (F i x)) =
        onAmbient ((L k).rep n) x) ∧
      ∀ x ∈ W, onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
        onAmbient (L k).value x := by
  intro I O K F τ T Ψ U Z D L h hWindows hT hL
  intro i j k W hik hij hjk hW hWi hWj hWk hcomp
  obtain ⟨hKi, hKiO, hBall, hSource, hF, hInv⟩ := hWindows i
  have hKj := (hWindows j).1
  have hKk := (hWindows k).1
  have hSecond :
      OverlapWindowLimitOf
        (fun n => overlapGaugeValue (Z i n) (fun y => Ψ j y (Z j n (F j y))))
        (D j) (L j) :=
    identify_window_sequences (F j) (Ψ j)
      (Z := Z j) (Z' := Z j) hij rfl (hL j)
  have hThird :
      OverlapWindowLimitOf
        (fun n => overlapGaugeValue (U i n) (fun y => Ψ k y (Z j n (F k y))))
        (D k) (L k) :=
    identify_window_sequences (F k) (Ψ k) hik hjk (hL k)
  have atEveryPoint (x : E4) (hx : x ∈ W) :
      (∀ n, onAmbient ((L i).rep n) x *
        T i x (onAmbient ((L j).rep n) (F i x)) =
          onAmbient ((L k).rep n) x) ∧
      onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
        onAmbient (L k).value x := by
    obtain ⟨B, hxB, hB, hBW, hBS, hImage⟩ :=
      local_ball_for_both_charts (F i) hW hWi (hKiO.trans hSource) hWj hx
    have hBi : B ⊆ K i := hBW.trans hWi
    have hBk : B ⊆ K k := hBW.trans hWk
    have hBoi : B ⊆ O i := hBi.trans hKiO
    have hBoj : F i '' B ⊆ O j :=
      ((Set.image_mono hBW).trans hWj).trans (hWindows j).2.1
    have hBok : B ⊆ O k := hBk.trans (hWindows k).2.1
    have hContinuous : ContinuousOn (T i) B :=
      (hT i).1.continuousOn.mono (hBoi.trans hSource)
    have hLocal :=
      restrict_chart_composition O F τ T Ψ i j k hB hBW hBoi hBoj hBok hT hcomp
    have products :=
      the_three_continuous_matrix_representatives_and_their_limits_keep_the_actual_transported_triple_law
        B (K i) (K j) (K k)
        (F i) (F j) (F k)
        (τ i) (τ j) (τ k)
        (T i) (T j) (T k)
        (Ψ i) (Ψ j) (Ψ k)
        (U i) (Z i) (Z j)
        (D i) (D j) (D k)
        (L i) (L j) (L k)
        hB (hBoi.trans hBall) hBS hF hInv
        hKi hKj hKk hBi hImage hBk
        hContinuous hLocal (hL i) hSecond hThird
    exact ⟨fun n => products.1 n x hxB, products.2 x hxB⟩
  constructor
  · intro n x hx
    exact (atEveryPoint x hx).1 n
  · intro x hx
    exact (atEveryPoint x hx).2

end KnotHolonomy.ProofExecution20261113.OriginalSimultaneousGaugeWindowsRetainTheTripleProductOnEveryCommonOpenPart
