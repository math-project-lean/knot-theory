import KnotHolonomy.ProofExecution20261113.OriginalEachFixedActualNormalizedGaugeHasAllFourStrongOrdersAtTheSamePhysicalCenter
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
import KnotHolonomy.ProofExecution20261113.OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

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
open OriginalEachFixedActualNormalizedGaugeHasAllFourStrongOrdersAtTheSamePhysicalCenter OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow
set_option maxHeartbeats 1180000000
set_option maxRecDepth 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryStrongNormalizedGaugeReturnsToItsActualFixedPhysicalFrameWithAllConnectionRows

private def asContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] E) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private def matrixProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * B)
    (fun A B C => add_mul A B C) (fun r A B => smul_mul_assoc r A B)
    (fun A B C => mul_add A B C) (fun r A B => mul_smul_comm r A B))

private theorem matrixSmooth {X : Set V} {a b : V → Matrix2}
    (ha : ContDiffOn ℝ 1 a X) (hb : ContDiffOn ℝ 1 b X) :
    ContDiffOn ℝ 1 (fun z => a z * b z) X :=
  (matrixProduct.contDiff.comp_contDiffOn ha).clm_apply hb

private theorem matrixRow {a b : V → Matrix2} {z : V}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : V) :
    fderiv ℝ (fun y => a y * b y) z v =
      a z * fderiv ℝ b z v + fderiv ℝ a z v * b z := by
  have ht : HasFDerivAt (fun y => matrixProduct (a y))
      (matrixProduct.comp (fderiv ℝ a z)) z :=
    matrixProduct.hasFDerivAt.comp z ha.hasFDerivAt
  change fderiv ℝ (fun y => matrixProduct (a y) (b y)) z v = _
  rw [(ht.clm_apply hb.hasFDerivAt).fderiv]
  rfl

private theorem unitL {a : Matrix2}
    (ha : a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : star a * a = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp ha).1

private theorem unitR {a : Matrix2}
    (ha : a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : a * star a = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp ha).1

private theorem transport (U T A G F H b c dG dA : Matrix2)
    (hu : star U * U = 1) (ha : star A * A = 1) (hg : G * star G = 1)
    (he : U * G = A * T)
    (hd : U * dG + (U * F - b * U) * G = A * (T * H - c * T) + dA * T) :
    (G * H - dG) * star G = F + star U * ((A * c - dA) * star A - b) * U := by
  let C := (A * c - dA) * star A
  have hc : C * A = A * c - dA := by
    dsimp only [C]
    rw [mul_assoc, ha, mul_one]
  have h : U * (G * H - dG) = (U * F + (C - b) * U) * G := by
    calc
      _ = U * G * H - (U * dG + (U * F - b * U) * G) + (U * F - b * U) * G := by
        rw [mul_sub, ← mul_assoc U G H]; abel
      _ = _ := by
        rw [hd, add_mul, sub_mul C b U, sub_mul (C * U) (b * U) G,
          mul_assoc C U G, he, ← mul_assoc C A T, hc]
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
  calc
    _ = star U * (U * (G * H - dG)) * star G := by rw [← mul_assoc (star U) U, hu, one_mul]
    _ = _ := by
      rw [h, mul_assoc (star U) _ (star G), mul_assoc _ G (star G), hg, mul_one,
        mul_add, ← mul_assoc (star U) U F, hu, one_mul, ← mul_assoc (star U) (C - b) U]

private theorem returnStrong {x : V} (hx : x ∈ Metric.ball (0 : V) 1)
    {U F b c : ℕ → V → Matrix2}
    (hu : StrongReadAt 3 x U) (hf : StrongReadAt 3 x F)
    (hb : StrongReadAt 3 x b) (hc : StrongReadAt 3 x c) :
    StrongReadAt 3 x (fun n z => F n z + star (U n z) * (c n z - b n z) * U n z) := by
  obtain ⟨_, _, lin, _, prod⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation 3 x hx
  obtain ⟨_, pair, _⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients 3 x hx
  let P := ContinuousLinearMap.fst ℝ Matrix2 Matrix2
  let Q := ContinuousLinearMap.snd ℝ Matrix2 Matrix2
  have hs := lin (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap U hu
  have hdiff := lin (P - Q) _ (pair c b hc hb)
  have hleft := prod _ _ univ (fun _ => matrixProduct) hs hdiff isOpen_univ (mem_univ _) contDiffOn_const
  have hfull := prod _ _ univ (fun _ => matrixProduct) hleft hu isOpen_univ (mem_univ _) contDiffOn_const
  exact lin (P + Q) _ (pair _ _ hf hfull)

theorem the_actual_inverse_middle_forward_gauge_carries_the_original_connection_to_strong_third_order_rows :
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
      (∀ n, ∀ z ∈ O, U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      ∀ (X : Set V), IsOpen X → x ∈ X → X ⊆ O →
      ∀ (m : ℕ) (t : ℕ → ℕ) (A : ℕ → V → Matrix2),
        (∀ n, ContDiffOn ℝ 1 (A n) X) →
        (∀ n, ∀ z ∈ X, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
        let D := fun (j : Fin 4) (g : V → Matrix2) z =>
          fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))
        StrongWithRowsAt 3 x A →
        (∀ j, StrongReadAt 3 x (fun n z =>
          (A n z * b j (t n) z - D j (A n) z) * star (A n z))) →
        let G := fun n z => star (U m z) * A n z * U (t n) z
        let Z := fun (j : Fin 4) n z =>
          (G n z * matrixRead (f (t n) j z) - D j (G n) z) * star (G n z)
        (∀ n, StrongWithRowsAt 3 x (fun _ => G n)) ∧
        (∀ n, ContDiffOn ℝ 1 (G n) X ∧
          ∀ z ∈ X, G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            ∀ j, D j (G n) z + Z j n z * G n z = G n z * matrixRead (f (t n) j z)) ∧
        ∀ j, StrongReadAt 3 x (Z j) := by
  intro k hk E Ω K O μ e x hx r f b U hr hf hb hU hd hu X ho hX hs m t A hA ha D hA' hC G Z
  have hx1 : x ∈ Metric.ball (0 : V) 1 :=
    Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1) hx
  have fixed := the_actual_native_reference_slots_and_strong_color_germs_recover_four_orders_of_each_fixed_gauge
    k hk x hx r f b U hr hf hb hU hd
  have hG : ∀ n, StrongWithRowsAt 3 x (fun _ => G n) := by
    obtain ⟨_, constant, _, product, _⟩ :=
      the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root 3 x hx1
    have hI := constant (fun _ => (1 : Matrix2)) X ho hX contDiffOn_const
    have hstar : StrongWithRowsAt 3 x (fun _ z => star (U m z)) := by
      have h := (the_same_local_weighted_unitary_comparisons_normalize_and_act_strongly_through_every_available_order
        3 x hx1).1 _ _ hI (fixed m).1
      simpa only [one_mul] using h
    intro n
    have hn := (the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition
      3 x hx1).1 A hA' (fun _ => n) (Or.inl ⟨n, fun _ => rfl⟩)
    exact product _ _ matrixProduct (product _ _ matrixProduct hstar hn) (fixed (t n)).1
  have hg : ∀ n, ContDiffOn ℝ 1 (G n) X := by
    have hi : ContDiffOn ℝ 1 (fun z => star (U m z)) X :=
      (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap.contDiff.comp_contDiffOn
        ((hU m).mono hs)
    exact fun n => matrixSmooth (matrixSmooth hi (hA n)) ((hU (t n)).mono hs)
  have hmem : ∀ n, ∀ z ∈ X, G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro n z hz
    let u : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨U m z, hu m z (hs hz)⟩
    let a : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨A n z, ha n z hz⟩
    let v : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨U (t n) z, hu (t n) z (hs hz)⟩
    exact (u⁻¹ * a * v).property
  have he : ∀ n, ∀ z ∈ X, U m z * G n z = A n z * U (t n) z := by
    intro n z hz
    dsimp only [G]
    rw [← mul_assoc, ← mul_assoc, unitR (hu m z (hs hz)), one_mul]
  refine ⟨hG, fun n => ⟨hg n, fun z hz => ⟨hmem n z hz, ?_⟩⟩, ?_⟩
  · intro j
    dsimp only [Z]
    rw [mul_assoc, unitL (hmem n z hz), mul_one]
    abel
  intro j
  have hUm := (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
    4 x hx1).1 _ (fixed m).1.2.1 3 (by decide)
  have strong := returnStrong hx1 hUm ((fixed m).2 j).1 ((fixed m).2 j).2 (hC j)
  refine (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
    3 x hx1).1 _ _ strong ?_
  filter_upwards [ho.mem_nhds hX] with z hz
  intro n
  have eq : (fun y => U m y * G n y) =ᶠ[𝓝 z] (fun y => A n y * U (t n) y) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact he n y hy
  have der := congrArg (fun L : V →L[ℝ] Matrix2 => L (EuclideanSpace.single j (1 : ℝ)))
    (eq.fderiv_eq (𝕜 := ℝ))
  have diff (q : V → Matrix2) (hq : ContDiffOn ℝ 1 q X) : DifferentiableAt ℝ q z :=
    (hq.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero
  change fderiv ℝ (fun y => U m y * G n y) z (EuclideanSpace.single j (1 : ℝ)) =
    fderiv ℝ (fun y => A n y * U (t n) y) z (EuclideanSpace.single j (1 : ℝ)) at der
  rw [matrixRow (diff _ ((hU m).mono hs)) (diff _ (hg n)),
    matrixRow (diff _ (hA n)) (diff _ ((hU (t n)).mono hs)),
    hd m z (hs hz) j, hd (t n) z (hs hz) j] at der
  exact (transport (U m z) (U (t n) z) (A n z) (G n z) (matrixRead (f m j z))
    (matrixRead (f (t n) j z)) (b j m z) (b j (t n) z) (D j (G n) z) (D j (A n) z)
    (unitL (hu m z (hs hz))) (unitL (ha n z hz)) (unitR (hmem n z hz)) (he n z hz) der).symm

end KnotHolonomy.ProofExecution20261113.OriginalEveryStrongNormalizedGaugeReturnsToItsActualFixedPhysicalFrameWithAllConnectionRows
