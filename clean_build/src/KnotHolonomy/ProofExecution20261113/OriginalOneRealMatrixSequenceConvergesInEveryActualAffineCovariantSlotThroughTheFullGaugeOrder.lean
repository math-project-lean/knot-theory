import KnotHolonomy.ProofExecution20261113.OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixSequenceKeepsAllLocalWordsAndTheTrueFirstRowsOnTheSameClosedBall
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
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
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation (axisOrdered)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient OriginalOneSmoothMatrixSequenceKeepsAllLocalWordsAndTheTrueFirstRowsOnTheSameClosedBall
set_option maxHeartbeats 1350000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRealMatrixSequenceConvergesInEveryActualAffineCovariantSlotThroughTheFullGaugeOrder

theorem one_actual_lift_sequence_controls_each_covariant_word_for_every_smooth_reference_and_all_first_matrix_limits :
  ∀ (x : V) (k : ℕ) (Y : V → Matrix2) (D : Set V),
    IsOpen D → x ∈ D → StrongWithRowsAt k x (fun _ => Y) →
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ D ∧
      let K := Metric.closedBall x R
      let μ := (volume : Measure V).restrict K
      ∃ A : ℕ → V → Matrix2,
        (∀ n, ContDiff ℝ ∞ (A n)) ∧
        (∀ᵐ z ∂μ, Tendsto (fun n => A n z) atTop (𝓝 (Y z)) ∧
          ∀ i : Fin 4, Tendsto (fun n => fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ)))
            atTop (𝓝 (fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ))))) ∧
        ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (v : Fin 4 → V) (L : V → Matrix2 →L[ℝ] E)
          (C₀ : Fin 4 → V → E →L[ℝ] E) (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ),
          ContDiffOn ℝ ∞ L D → (∀ i, ContDiffOn ℝ ∞ (C₀ i) D) →
          (∀ i j l, ContDiffOn ℝ ∞ (fun z => Γ z i j l) D) →
          ∀ B : ∀ p : ℕ, (Fin p → Fin 4) → ℕ → V → E,
            (∀ w n z, z ∈ D → B 0 w n z = L z (A n z)) →
            (∀ p, p < k+1 → ∀ i (w : Fin p → Fin 4) n z, z ∈ D →
              B (p+1) (Fin.cons i w) n z =
                fderiv ℝ (B p w n) z (v i) + C₀ i z (B p w n z) -
                  ∑ l : Fin p, ∑ j : Fin 4, Γ z i (w l) j • B p (Function.update w l j) n z) →
            ∀ p, p ≤ k+1 → ∀ w,
              (∀ n, ContDiffOn ℝ ∞ (B p w n) D ∧ MemLp (B p w n) 2 μ) ∧
              ∃ u : V → E, MemLp u 2 μ ∧
                Tendsto (fun n => eLpNorm (fun z => B p w n z - u z) 2 μ) atTop (𝓝 0) := by
  intro x k Y D hD hx hY
  obtain ⟨R, hR, hK, A, u, hA, _, _, hlim, hae⟩ :=
    a_single_smooth_matrix_approximation_has_the_actual_pointwise_first_rows_and_all_ordered_metric_limits
      x k Y D hD hx hY
  refine ⟨R, hR, hK, ?_⟩
  intro K μ
  refine ⟨A, hA, hae, ?_⟩
  have hc : IsCompact K := isCompact_closedBall x R
  have hbase : StrongOrderedOn D K (k+1) A :=
    ⟨fun n => (hA n).contDiffOn, fun l hl => ⟨u l, hlim l hl⟩⟩
  intro E _ _ v L C₀ Γ hL hC hΓ B hz hs
  have calcE (m : ℕ) :=
    the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions
      D K hD hc hK m (E := E)
  have start : StrongOrderedOn D K (k+1) (fun n z => L z (A n z)) :=
    (the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions
      D K hD hc hK (k+1) (E := Matrix2)).2.2.2 L A hL hbase
  have hall (p : ℕ) (hp : p ≤ k+1) (w : Fin p → Fin 4) :
      StrongOrderedOn D K (k+1-p) (B p w) := by
    induction p with
    | zero =>
      exact ((calcE (k+1)).1 _ start).2.1 _ (fun n z h => hz w n z h)
    | succ p ih =>
      let m := k+1-(p+1)
      have prev (q : Fin p → Fin 4) : StrongOrderedOn D K (m+1) (B p q) := by
        rw [show m+1 = k+1-p by unfold m; omega]
        exact ih (by omega) q
      have low (q : Fin p → Fin 4) : StrongOrderedOn D K m (B p q) :=
        ((calcE (m+1)).1 _ (prev q)).1 m (Nat.le_succ _)
      suffices step : ∀ i (q : Fin p → Fin 4),
          StrongOrderedOn D K m (B (p+1) (Fin.cons i q)) by
        simpa only [Fin.cons_self_tail] using step (w 0) (Fin.tail w)
      intro i q
      have hd := (calcE m).2.2.1 _ (prev q) (v i)
      have hb := (calcE m).2.2.2 (C₀ i) _ (hC i) (low q)
      have hn := (calcE m).2.2.2 (fun _ => -(ContinuousLinearMap.id ℝ E))
        _ contDiffOn_const hb
      have hadd : StrongOrderedOn D K m
          (fun n z => fderiv ℝ (B p q n) z (v i) + C₀ i z (B p q n z)) := by
        simpa only [neg_apply, ContinuousLinearMap.id_apply, sub_neg_eq_add] using
          ((calcE m).1 _ hd).2.2 _ hn
      have hsum : StrongOrderedOn D K m (fun n z =>
          ∑ l : Fin p, ∑ j : Fin 4, Γ z i (q l) j • B p (Function.update q l j) n z) := by
        apply (calcE m).2.1 (fun l : Fin p => fun n z =>
          ∑ j : Fin 4, Γ z i (q l) j • B p (Function.update q l j) n z)
        intro l
        apply (calcE m).2.1 (fun j : Fin 4 => fun n z =>
          Γ z i (q l) j • B p (Function.update q l j) n z)
        intro j
        have hcoef : ContDiffOn ℝ ∞
            (fun z => Γ z i (q l) j • ContinuousLinearMap.id ℝ E) D :=
          (hΓ i (q l) j).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ E))
        exact (calcE m).2.2.2 _ _ hcoef (low (Function.update q l j))
      have hr := ((calcE m).1 _ hadd).2.2 _ hsum
      exact ((calcE m).1 _ hr).2.1 _ (fun n z h => hs p hp i q n z h)
  intro p hp w
  have hw := hall p hp w
  obtain ⟨a, ha, hm, ht⟩ := hw.2 [] (Nat.zero_le _)
  exact ⟨fun n => ⟨hw.1 n, hm n⟩, a, ha, ht⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneRealMatrixSequenceConvergesInEveryActualAffineCovariantSlotThroughTheFullGaugeOrder
