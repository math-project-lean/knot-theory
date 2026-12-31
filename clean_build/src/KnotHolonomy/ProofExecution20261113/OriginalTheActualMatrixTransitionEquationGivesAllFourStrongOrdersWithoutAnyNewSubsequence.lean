import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheFourActualClassicalDerivativesRecoverOneMoreStrongOrderWithoutChangingSequences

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
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalTheFourActualClassicalDerivativesRecoverOneMoreStrongOrderWithoutChangingSequences OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
set_option maxHeartbeats 885000000
set_option maxRecDepth 156000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence

private theorem lower_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {x : V} (f : ℕ → V → E) (hf : StrongReadAt k x f)
    (i : ℕ) (hi : i ≤ k) : StrongReadAt i x f := by
  intro L
  obtain ⟨R, hr, hsub, hc, hb, hpt, a, ha, hjet⟩ := hf L
  refine ⟨R, hr, hsub, hc, hb, hpt, a, ?_, ?_⟩
  · exact fun n => ⟨same_original_ordered_weak_jets_restrict_in_order _ i k hi
      (a n) (ha n).1, (ha n).2⟩
  · exact fun l hl => hjet l (hl.trans hi)

private theorem pair_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {x : V} (hx : x ∈ Metric.ball (0 : V) 1)
    (f : ℕ → V → E) (g : ℕ → V → F) (hf : StrongReadAt k x f)
    (hg : StrongReadAt k x g) : StrongReadAt k x (fun n z => (f n z, g n z)) := by
  intro L
  obtain ⟨_, hloc, _, hsum, _⟩ :=
    bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products
      k x hx
  let w : Bool → ℕ → V → C := fun b n z =>
    cond b ((L.comp (.inl ℝ E F)) (f n z)) ((L.comp (.inr ℝ E F)) (g n z))
  have hw : ∀ b, StrongColorAt k x (w b) := by
    intro b
    cases b
    · exact hg (L.comp (.inr ℝ E F))
    · exact hf (L.comp (.inl ℝ E F))
  refine hloc _ _ (hsum w hw) (Eventually.of_forall fun z n => ?_)
  rw [Fintype.sum_bool]
  exact L.comp_inl_add_comp_inr (f n z, g n z)

theorem local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients :
  ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℕ → V → E), StrongReadAt k x f → ∀ i ≤ k, StrongReadAt i x f) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : ℕ → V → E) (g : ℕ → V → F), StrongReadAt k x f → StrongReadAt k x g →
      StrongReadAt k x (fun n z => (f n z, g n z))) ∧
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (f : ℕ → V → F) (O : Set V), IsOpen O → x ∈ O →
      (∀ n, ContDiffOn ℝ 1 (f n) O) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖f n z‖ ≤ B) →
      (∀ z ∈ O, CauchySeq (fun n => f n z)) →
      let d := fun (j : Fin 4) n z => fderiv ℝ (f n) z (EuclideanSpace.single j (1 : ℝ))
      ((∀ i ≤ k, StrongReadAt i x f → ∀ j, StrongReadAt i x (d j)) → StrongReadAt (k+1) x f) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (a : ℕ → V → E) (T : Fin 4 → V → F →L[ℝ] E →L[ℝ] F),
        StrongReadAt k x a → (∀ j, ContDiffOn ℝ ∞ (T j) O) →
        (∀ᶠ z in 𝓝 x, ∀ n j, d j n z = T j z (f n z) (a n z)) →
        StrongReadAt (k+1) x f := by
  intro k x hx
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ f hf i hi
    exact lower_read f hf i hi
  · intro E _ _ F _ _ f g hf hg
    exact pair_read hx f g hf hg
  intro F _ _ _ f O hO hxO hc hb hpt d
  have hread : ∀ L : F →L[ℝ] C, StrongColorAt 0 x (fun n z => L (f n z)) ∧
      ∀ i : ℕ, (∀ j, StrongReadAt i x (d j)) →
        StrongColorAt (i+1) x (fun n z => L (f n z)) := by
    intro L
    have hcomp : ∀ n, ContDiffOn ℝ 1 (fun z => L (f n z)) O :=
      fun n => L.contDiff.comp_contDiffOn (hc n)
    obtain ⟨B, hB, hbound⟩ := hb
    obtain ⟨hz, hstep⟩ :=
      the_same_bounded_color_sequence_has_order_zero_and_gains_one_order_from_its_four_rows
        x (fun n z => L (f n z)) O hO hxO hx (fun n => (hcomp n).continuousOn)
        ⟨‖L‖ * B, mul_nonneg (norm_nonneg _) hB, fun n z hzo =>
          (L.le_opNorm (f n z)).trans
            (mul_le_mul_of_nonneg_left (hbound n z hzo) (norm_nonneg _))⟩
        (fun z hzo => L.lipschitzWith.uniformContinuous.comp_cauchySeq (hpt z hzo))
    refine ⟨hz, ?_⟩
    intro i hd
    refine hstep i (fun j n z => L (d j n z)) hcomp (fun j => hd j L) ?_
    filter_upwards [hO.mem_nhds hxO] with z hzo
    intro n j
    have hf : DifferentiableAt ℝ (f n) z :=
      (hc n).differentiableOn_one.differentiableAt (hO.mem_nhds hzo)
    have he : fderiv ℝ (fun y => L (f n y)) z = L.comp (fderiv ℝ (f n) z) :=
      (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    rw [he]
    rfl
  have gain : (∀ i ≤ k, StrongReadAt i x f → ∀ j, StrongReadAt i x (d j)) →
      StrongReadAt (k+1) x f := by
    intro recStep
    have hall : ∀ m ≤ k+1, StrongReadAt m x f := by
      intro m
      induction m with
      | zero => exact fun _ L => (hread L).1
      | succ i ih =>
        intro hi L
        have hik : i ≤ k := Nat.le_of_succ_le_succ hi
        exact (hread L).2 i (recStep i hik (ih (Nat.le_succ_of_le hik)))
    exact hall _ le_rfl
  refine ⟨gain, ?_⟩
  intro E _ _ _ a T ha hT heq
  apply gain
  intro i hi hfi j
  obtain ⟨hloc, _, _, _, hprod⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      i x hx
  refine hloc _ _ (hprod f a O (T j) hfi (lower_read a ha i hi) hO hxO (hT j)) ?_
  filter_upwards [heq] with z hz
  exact fun n => (hz n j).symm

end KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
