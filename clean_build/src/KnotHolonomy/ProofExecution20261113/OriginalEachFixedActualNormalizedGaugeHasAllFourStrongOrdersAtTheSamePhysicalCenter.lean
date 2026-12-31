import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalAffineWindowHasTheSameOrderedChartJetsAndContinuousValue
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
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet same_fixed_linear_read_keeps_the_literal_zero_word)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 170000
set_option maxHeartbeats 941000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachFixedActualNormalizedGaugeHasAllFourStrongOrdersAtTheSamePhysicalCenter

private def takeSlot (j : Fin 4) : FullRead 1 →L[ℝ] EuclideanSpace ℝ (Fin Colors) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun c : Fin Colors => u (![j], c))
      map_add' := by intro u v; apply PiLp.ext; intro c; rfl
      map_smul' := by intro t u; apply PiLp.ext; intro c; rfl }

private theorem freezeEntry {x : V} {f : ℕ → V → Matrix2}
    (hf : StrongReadAt 3 x f) (n : ℕ) : StrongReadAt 3 x (fun _ => f n) := by
  intro L
  obtain ⟨R, hr, hs, hc, ⟨B, hb, hm⟩, _, a, ha, _⟩ := hf L
  exact ⟨R, hr, hs, fun _ => hc n, ⟨B, hb, fun _ => hm n⟩,
    fun z _ => cauchySeq_const (L (f n z)), fun _ => a n, fun _ => ha n,
    fun l _ => cauchySeq_const (a n l)⟩

private theorem fromSlots {k : ℕ} (hk : 3 ≤ k)
    {x : V} {Ω : Set V} {R : ℝ} (hr : 0 < R)
    (hs : Metric.closedBall x R ⊆ Metric.ball (0 : V) 1)
    (hΩ : Metric.closedBall x R ⊆ Ω)
    (g : V → ASDAdjoint.AdjointModel)
    (hg : ContinuousOn g (Metric.closedBall x R))
    (J : List (Fin 4) → Lp (FullRead 1) 2 ((volume : Measure V).restrict Ω))
    (hw : OrderedWeakJets Ω k J) (j : Fin 4)
    (hz : ∀ᵐ z ∂(volume : Measure V).restrict Ω, ∀ c : Fin Colors,
      (J [] z) (![j], c) = (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr (g z) c) :
    StrongReadAt 3 x (fun _ => g) := by
  intro L
  let e := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let A := L.comp (e.repr.symm.toContinuousLinearMap.comp (takeSlot j))
  let a : Slots Ω := fun l => A.compLpL 2 ((volume : Measure V).restrict Ω) (J l)
  have ha : OrderedWeakJets Ω 3 a :=
    same_original_ordered_weak_jets_restrict_in_order Ω 3 k hk a
      (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet A Ω k J hw)
  have he : (fun z => a [] z) =ᵐ[(volume : Measure V).restrict Ω] fun z => L (g z) := by
    refine (same_fixed_linear_read_keeps_the_literal_zero_word A Ω J).trans ?_
    filter_upwards [hz] with z hz'
    have ht : takeSlot j (J [] z) = e.repr (g z) := by
      apply PiLp.ext
      exact hz'
    change L (e.repr.symm (takeSlot j (J [] z))) = L (g z)
    rw [ht, LinearIsometryEquiv.symm_apply_apply]
  let D := Metric.ball x R
  have hD : D ⊆ Ω := Metric.ball_subset_closedBall.trans hΩ
  have hc : ContinuousOn (fun z => L (g z)) (Metric.closedBall x R) :=
    L.continuous.comp_continuousOn hg
  obtain ⟨B, hB⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hc
  let u : Slots D := fun l => physicalRestriction Ω D hD (a l)
  refine ⟨R, hr, hs, fun _ => hc.mono Metric.ball_subset_closedBall,
    ⟨max 0 B, le_max_left _ _, fun _ z hz' =>
      (hB z (Metric.ball_subset_closedBall hz')).trans (le_max_right _ _)⟩,
    fun z _ => cauchySeq_const (L (g z)), fun _ => u, ?_, fun l _ => cauchySeq_const (u l)⟩
  exact fun _ => ⟨same_actual_ordered_weak_jets_restrict_to_the_smaller_patch Ω D hD 3 a ha,
    (same_physical_restriction_has_the_literal_read Ω D hD (a [])).trans
      (ae_mono (Measure.restrict_mono hD le_rfl) he)⟩
private def asContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] E) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private def matrixProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * B)
    (fun A B C => add_mul A B C) (fun r A B => smul_mul_assoc r A B)
    (fun A B C => mul_add A B C) (fun r A B => mul_smul_comm r A B))

private theorem gainRows {x : V} (hx : x ∈ Metric.ball (0 : V) 1)
    {O : Set V} (ho : IsOpen O) (hxo : x ∈ O)
    (u : V → Matrix2) (hu : ContDiffOn ℝ 1 u O)
    (f b : Fin 4 → V → Matrix2)
    (h : ∀ j, StrongReadAt 3 x (fun _ => f j) ∧ StrongReadAt 3 x (fun _ => b j))
    (hd : ∀ z ∈ O, ∀ j, fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ)) =
      u z * f j z - b j z * u z) :
    StrongWithRowsAt 3 x (fun _ => u) := by
  obtain ⟨lower, _, gain⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients 3 x hx
  have step : ∀ i ≤ 3, StrongReadAt i x (fun _ => u) → ∀ j : Fin 4,
      StrongReadAt i x (fun _ z => fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ))) := by
    intro i hi hiu j
    obtain ⟨congr, _, lin, _, prod⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation i x hx
    obtain ⟨_, pair, _⟩ := local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients i x hx
    have p := prod _ _ univ (fun _ => matrixProduct) hiu (lower _ (h j).1 i hi)
      isOpen_univ (mem_univ _) contDiffOn_const
    have q := prod _ _ univ (fun _ => matrixProduct) (lower _ (h j).2 i hi) hiu
      isOpen_univ (mem_univ _) contDiffOn_const
    let S := ContinuousLinearMap.fst ℝ Matrix2 Matrix2 - ContinuousLinearMap.snd ℝ Matrix2 Matrix2
    refine congr _ _ (lin S _ (pair _ _ p q)) ?_
    filter_upwards [ho.mem_nhds hxo] with z hz
    exact fun _ => (hd z hz j).symm
  obtain ⟨R, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hxo)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    (hu.continuousOn.mono hs)
  have h4 := (gain (fun _ => u) (Metric.ball x R) Metric.isOpen_ball
    (Metric.mem_ball_self hr) (fun _ => hu.mono (Metric.ball_subset_closedBall.trans hs))
    ⟨max 0 B, le_max_left _ _, fun _ z hz =>
      (hB z (Metric.ball_subset_closedBall hz)).trans (le_max_right _ _)⟩
    (fun z _ => cauchySeq_const (u z))).1 step
  have h3 := (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients 4 x hx).1 _ h4 3 (by decide)
  exact ⟨⟨O, ho, hxo, fun _ => hu⟩, h4, step 3 le_rfl h3⟩

theorem the_actual_native_reference_slots_and_strong_color_germs_recover_four_orders_of_each_fixed_gauge :
  ∀ (k : ℕ), 3 ≤ k →
    let E := ASDAdjoint.AdjointModel
    let Ω := Metric.ball (0 : V) (1/2 : ℝ)
    let K := Metric.closedBall (0 : V) (1/4 : ℝ)
    let O := Metric.ball (0 : V) (1/8 : ℝ)
    let μ := (volume : Measure V).restrict Ω
    let e := stdOrthonormalBasis ℝ E
    ∀ (x : V), x ∈ O →
    ∀ (r : Fin 4 → V → E) (f : ℕ → Fin 4 → V → E)
      (b : Fin 4 → ℕ → V → Matrix2) (U : ℕ → V → Matrix2),
      (∀ j, ContDiffOn ℝ ∞ (r j) Ω) →
      (∀ n, (∀ j, ContinuousOn (f n j) K) ∧
        ∃ J : List (Fin 4) → Lp (FullRead 1) 2 μ,
          OrderedWeakJets Ω k J ∧
          ∀ᵐ z ∂μ, ∀ j (c : Fin Colors), (J [] z).ofLp (![j], c) =
            e.repr (f n j z - r j z) c) →
      (∀ j, StrongReadAt 3 x (b j)) →
      (∀ n, ContDiffOn ℝ 1 (U n) O) →
      (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (U n) z (EuclideanSpace.single j (1 : ℝ)) =
        U n z * matrixRead (f n j z) - b j n z * U n z) →
      ∀ n, StrongWithRowsAt 3 x (fun _ => U n) ∧
        ∀ j, StrongReadAt 3 x (fun _ z => matrixRead (f n j z)) ∧
          StrongReadAt 3 x (fun _ => b j n) := by
  intro k hk E Ω K O μ e x hx r f b U hr hf hb hU hd n
  have ho : IsOpen O := Metric.isOpen_ball
  have hΩ : O ⊆ Ω := Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1/2)
  have hK : O ⊆ K := (Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1/4)).trans
    Metric.ball_subset_closedBall
  have h1 : O ⊆ Metric.ball (0 : V) 1 :=
    Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1)
  have hx1 := h1 hx
  obtain ⟨R, hR, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨hc, J, hw, hz⟩ := hf n
  obtain ⟨read, _, hread, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hall : ∀ j, StrongReadAt 3 x (fun _ z => matrixRead (f n j z)) ∧
          StrongReadAt 3 x (fun _ => b j n) := by
    intro j
    refine ⟨?_, freezeEntry (hb j) n⟩
    have hg := fromSlots hk hR (hs.trans h1) (hs.trans hΩ)
      (fun z => f n j z - r j z)
      (((hc j).mono (hs.trans hK)).sub ((hr j).continuousOn.mono (hs.trans hΩ))) J hw j
      (by filter_upwards [hz] with z h; exact h j)
    have hbase := (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      2 x hx1).2.1 (r j) Ω Metric.isOpen_ball (hΩ hx) (hr j)
    obtain ⟨_, pair, _⟩ :=
      local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients 3 x hx1
    obtain ⟨congr, _, lin, _⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation 3 x hx1
    let S := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
    refine congr _ _ (lin (read.comp S) _ (pair _ _ hg hbase.2.1)) ?_
    refine Eventually.of_forall fun z _ => ?_
    change read (f n j z - r j z + r j z) = matrixRead (f n j z)
    rw [sub_add_cancel, hread]
  exact ⟨gainRows hx1 ho hx (U n) (hU n) (fun j z => matrixRead (f n j z))
    (fun j => b j n) hall (hd n), hall⟩

end KnotHolonomy.ProofExecution20261113.OriginalEachFixedActualNormalizedGaugeHasAllFourStrongOrdersAtTheSamePhysicalCenter
