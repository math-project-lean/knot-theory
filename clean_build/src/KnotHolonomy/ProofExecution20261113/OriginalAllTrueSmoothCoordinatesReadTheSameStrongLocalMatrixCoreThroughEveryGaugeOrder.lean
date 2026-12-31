import KnotHolonomy.ProofExecution20261113.OriginalSmoothChangesOfCoordinatesKeepAllOrderedLimitsInTheActualCovariantRecursion
import KnotHolonomy.ProofExecution20261113.OriginalOneRealMatrixSequenceConvergesInEveryActualAffineCovariantSlotThroughTheFullGaugeOrder
import KnotHolonomy.ProofExecution20261113.OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient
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
open OriginalSmoothChangesOfCoordinatesKeepAllOrderedLimitsInTheActualCovariantRecursion OriginalOneRealMatrixSequenceConvergesInEveryActualAffineCovariantSlotThroughTheFullGaugeOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTrueSmoothCoordinatesReadTheSameStrongLocalMatrixCoreThroughEveryGaugeOrder

theorem one_matrix_sequence_and_its_true_first_rows_control_all_covariant_limits_in_any_regular_coordinates :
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
        MemLp Y 2 μ ∧ (∀ n, MemLp (A n) 2 μ) ∧
        Tendsto (fun n => eLpNorm (fun z => A n z - Y z) 2 μ) atTop (𝓝 0) ∧
        ∀ (O Q : Set V), IsOpen O → IsCompact Q → Q ⊆ O → Q ⊆ K →
    ∀ (F G : V → V), ContDiffOn ℝ ∞ F O →
      (∀ z ∈ O, ContDiffAt ℝ ∞ G (F z) ∧ G (F z) = z ∧
        ∀ᶠ y in 𝓝 (F z), F (G y) = y) →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (C₀ : Fin 4 → V → E →L[ℝ] E) (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (fun z => C₀ i (F z)) O) →
        (∀ i j l, ContDiffOn ℝ ∞ (fun z => Γ (F z) i j l) O) →
        let Word := fun k : ℕ => Fin k → Fin 4
        let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (L : V → Matrix2 →L[ℝ] E), ContDiffOn ℝ ∞ L O →
        ∃ D : ∀ p : ℕ, (V → E) → Word p → V → E,
          (∀ f w, D 0 f w = f) ∧
          (∀ p f i (w : Word p) y, D (p+1) f (Fin.cons i w) y =
            fderiv ℝ (D p f w) y (d i) + C₀ i y (D p f w y) -
              ∑ l : Fin p, ∑ j : Fin 4, Γ y i (w l) j • D p f (Function.update w l j) y) ∧
          ∀ f : ℕ → V → E, (∀ n z, z ∈ O → f n (F z) = L z (A n z)) →
            ∀ p, p ≤ k+1 → ∀ w : Word p,
              let B := fun n z => D p (f n) w (F z)
              let ρ := (volume : Measure V).restrict Q
              (∀ n, MemLp (B n) 2 ρ) ∧
              ∃ u : V → E, MemLp u 2 ρ ∧
                Tendsto (fun n => eLpNorm (fun z => B n z - u z) 2 ρ) atTop (𝓝 0) := by
  intro x k Y D hD hx hY
  obtain ⟨R, hR, hK, A, hA, hae, hall⟩ :=
    one_actual_lift_sequence_controls_each_covariant_word_for_every_smooth_reference_and_all_first_matrix_limits
      x k Y D hD hx hY
  refine ⟨R, hR, hK, ?_⟩
  intro K μ
  let J := fun (p : ℕ) (w : Fin p → Fin 4) (n : ℕ) => axisOrdered (List.ofFn w) (A n)
  have heuc := hall (E := Matrix2) (fun i => EuclideanSpace.single i (1 : ℝ))
    (fun _ => ContinuousLinearMap.id ℝ Matrix2) (fun _ _ => 0) (fun _ _ _ _ => 0)
    contDiffOn_const (fun _ => contDiffOn_const) (fun _ _ _ => contDiffOn_const)
    J (fun _ _ _ _ => rfl) (by
      intro p _ i w n z _
      simp [J, axisOrdered])
  have hbase : StrongOrderedOn D K (k+1) A := by
    refine ⟨fun n => (hA n).contDiffOn, fun l hl => ?_⟩
    have ht := heuc l.length hl l.get
    unfold J at ht
    rw [List.ofFn_get] at ht
    obtain ⟨hn, u, hu, ht⟩ := ht
    exact ⟨u, hu, fun n => (hn n).2, ht⟩
  obtain ⟨u, hu, hn, ht⟩ := hbase.2 [] (Nat.zero_le _)
  change Tendsto (fun n => eLpNorm (A n - u) 2 μ) atTop (𝓝 0) at ht
  have hm : TendstoInMeasure μ A atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ht
  obtain ⟨s, hs, hsub⟩ := hm.exists_seq_tendsto_ae
  have heq : u =ᵐ[μ] Y := by
    filter_upwards [hsub, hae] with z hz hy
    exact tendsto_nhds_unique hz (hy.1.comp hs.tendsto_atTop)
  refine ⟨A, hA, hae, (memLp_congr_ae heq).mp hu, hn, ?_, ?_⟩
  · apply ht.congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [heq] with z hz
    exact congrArg (fun v => A n z - v) hz
  intro O Q ho hc hqo hqk F G hF hG E _ _ C₀ Γ hC hΓ Word d L hL
  have hμ : (volume : Measure V).restrict Q ≤ μ :=
    Measure.restrict_mono hqk le_rfl
  have hQ : StrongOrderedOn O Q (k+1) A := by
    refine ⟨fun n => (hA n).contDiffOn, fun l hl => ?_⟩
    obtain ⟨v, hv, hm', hvlim⟩ := hbase.2 l hl
    refine ⟨v, hv.mono_measure hμ, fun n => (hm' n).mono_measure hμ, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlim
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hread :=
    (the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions
      O Q ho hc hqo (k+1) (E := Matrix2)).2.2.2 L A hL hQ
  obtain ⟨T, hzero, hstep, hstrong⟩ :=
    every_local_inverse_reads_the_whole_unscaled_covariant_recursion_on_the_same_compact_domain
      O Q ho hc hqo F G hF hG C₀ Γ hC hΓ
  refine ⟨T, hzero, hstep, ?_⟩
  intro f hf p hp w B ρ
  have hcomp : StrongOrderedOn O Q (k+1) (fun n z => f n (F z)) :=
    ((the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions
      O Q ho hc hqo (k+1) (E := E)).1 _ hread).2.1 _ hf
  obtain ⟨v, hv, hb, hlim⟩ := (hstrong (k+1) f hcomp p hp w).2 [] (Nat.zero_le _)
  exact ⟨hb, v, hv, hlim⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllTrueSmoothCoordinatesReadTheSameStrongLocalMatrixCoreThroughEveryGaugeOrder
