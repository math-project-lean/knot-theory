import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence
import KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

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
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 950000000
set_option maxRecDepth 166000
open OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
set_option maxHeartbeats 1060000000
set_option maxRecDepth 176000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

private def asContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] E) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private def matrixProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * B)
    (fun A B C => add_mul A B C) (fun r A B => smul_mul_assoc r A B)
    (fun A B C => mul_add A B C) (fun r A B => mul_smul_comm r A B))

private theorem reindexCauchy {G : Type} [UniformSpace G]
    {u : ℕ → G} (hu : CauchySeq u) (t : ℕ → ℕ)
    (ht : (∃ m, ∀ n, t n = m) ∨ Tendsto t atTop atTop) :
    CauchySeq (fun n => u (t n)) := by
  rcases ht with ⟨m, hm⟩ | h
  · rw [show t = fun _ => m from funext hm]
    exact cauchySeq_const _
  · exact hu.comp_tendsto h

private theorem reindexRead {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : V} {f : ℕ → V → G} (hf : StrongReadAt k x f)
    (t : ℕ → ℕ) (ht : (∃ m, ∀ n, t n = m) ∨ Tendsto t atTop atTop) :
    StrongReadAt k x (fun n => f (t n)) := by
  intro L
  obtain ⟨r, hr, hsub, hc, ⟨B, hB, hb⟩, hp, u, hu, hj⟩ := hf L
  exact ⟨r, hr, hsub, fun n => hc (t n), ⟨B, hB, fun n => hb (t n)⟩,
    fun z hz => reindexCauchy (hp z hz) t ht, fun n => u (t n),
    fun n => hu (t n), fun l hl => reindexCauchy (hj l hl) t ht⟩

theorem the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition :
  ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    (∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : ℕ → V → G), StrongWithRowsAt k x f →
      ∀ t : ℕ → ℕ, ((∃ m, ∀ n, t n = m) ∨ Tendsto t atTop atTop) →
        StrongWithRowsAt k x (fun n => f (t n))) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (R : E →L[ℝ] Matrix2)
      (F : OpenPartialHomeomorph V V) (O : Set V)
      (τ : V → E →L[ℝ] E) (c : Fin 4 → V → E)
      (a b : Fin 4 → ℕ → V → E) (H : ℕ → V → Matrix2),
      ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
      IsOpen O → x ∈ O → O ⊆ F.source →
      ContDiffOn ℝ ∞ τ F.source → (∀ j, ContDiffOn ℝ ∞ (c j) F.source) →
      (∀ j, StrongReadAt k x (a j)) → (∀ j, StrongReadAt k (F x) (b j)) →
      (∀ n, ContDiffOn ℝ 1 (H n) O) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖H n z‖ ≤ B) →
      (∀ z ∈ O, CauchySeq (fun n => H n z)) →
      let P := fun (i j : Fin 4) z =>
        (fderiv ℝ (fun u => F u) z (EuclideanSpace.single i (1 : ℝ))).ofLp j
      let right := fun (i : Fin 4) n z =>
        τ z (∑ j : Fin 4, P i j z • b j n (F z)) + c i z
      (∀ᶠ z in 𝓝 x, ∀ n i,
        fderiv ℝ (H n) z (EuclideanSpace.single i (1 : ℝ)) =
          H n z * R (right i n z) - R (a i n z) * H n z) →
      StrongWithRowsAt k x H := by
  intro k x hx
  constructor
  · intro G _ _ f hf t ht
    obtain ⟨⟨U, ho, hu, hc⟩, hr, hd⟩ := hf
    exact ⟨⟨U, ho, hu, fun n => hc (t n)⟩, reindexRead hr t ht,
      fun i => reindexRead (hd i) t ht⟩
  intro E _ _ _ R F O τ c a b H hF hi ho hxo hos hτ hc ha hb hH hbound hpt P right heq
  have hxs := hos hxo
  obtain ⟨lower, pair, gain⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients k x hx
  obtain ⟨_, _, read, sumRead, prodRead⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx
  have fixed : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : V → G), ContDiffOn ℝ ∞ f F.source → StrongReadAt k x (fun _ => f) := by
    intro G _ _ f hf
    have h := (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      k x hx).2.1 f F.source F.open_source hxs hf
    exact (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      (k+1) x hx).1 _ h.2.1 k (Nat.le_succ k)
  have pull (j : Fin 4) : StrongReadAt k x (fun n z => b j n (F z)) := by
    intro L
    exact a_smooth_physical_change_of_chart_pulls_back_every_ordered_strong_color_germ_without_extraction
      F hF hi x hx hxs k _ (hb j L)
  have hr (i : Fin 4) : StrongReadAt k x (right i) := by
    let s := fun n z => ∑ j : Fin 4, P i j z • b j n (F z)
    have hs : StrongReadAt k x s := by
      refine sumRead (fun (j : Fin 4) n z => P i j z • b j n (F z)) ?_
      intro j
      have hv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => F w) z
          (EuclideanSpace.single i (1 : ℝ))) F.source :=
        (hF.fderiv_of_isOpen F.open_source (m := ∞) (by simp)).clm_apply contDiffOn_const
      let πj : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
      have hj : ContDiffOn ℝ ∞ (fun z => πj (fderiv ℝ (fun w => F w) z
          (EuclideanSpace.single i (1 : ℝ)))) F.source :=
        πj.contDiff.comp_contDiffOn hv
      have hP : ContDiffOn ℝ ∞ (P i j) F.source := hj
      let T : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
      exact prodRead _ _ O (fun _ => T) (fixed _ hP) (pull j) ho hxo contDiffOn_const
    let ev : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
    have ht : StrongReadAt k x (fun n z => τ z (s n z)) :=
      prodRead s _ O (fun _ => ev) hs (fixed τ hτ) ho hxo contDiffOn_const
    exact read (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) _
      (pair _ _ ht (fixed _ (hc i)))
  let D := fun (j : Fin 4) n z => fderiv ℝ (H n) z (EuclideanSpace.single j (1 : ℝ))
  have step : ∀ i ≤ k, StrongReadAt i x H → ∀ j, StrongReadAt i x (D j) := by
    intro i hik h j
    obtain ⟨eqRead, _, mapRead, _, mulRead⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation i x hx
    obtain ⟨_, hpair, _⟩ :=
      local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients i x hx
    have h1 : StrongReadAt i x (fun n z => H n z * R (right j n z)) :=
      mulRead H _ O (fun _ => matrixProduct) h (mapRead R _ (lower _ (hr j) i hik)) ho hxo contDiffOn_const
    have h2 : StrongReadAt i x (fun n z => R (a j n z) * H n z) :=
      mulRead _ H O (fun _ => matrixProduct) (mapRead R _ (lower _ (ha j) i hik)) h ho hxo contDiffOn_const
    have hsub : StrongReadAt i x (fun n z => H n z * R (right j n z) - R (a j n z) * H n z) :=
      mapRead (ContinuousLinearMap.fst ℝ Matrix2 Matrix2 - ContinuousLinearMap.snd ℝ Matrix2 Matrix2)
        _ (hpair _ _ h1 h2)
    refine eqRead _ _ hsub ?_
    filter_upwards [heq] with z hz
    exact fun n => (hz n j).symm
  have hk := (gain H O ho hxo hH hbound hpt).1 step
  have hk' := (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
    (k+1) x hx).1 H hk k (Nat.le_succ k)
  exact ⟨⟨O, ho, hxo, hH⟩, hk, step k le_rfl hk'⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
