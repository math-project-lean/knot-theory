import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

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

open OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoLocalReadingsOfOneConnectionHaveAStrongRelativeTransition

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


private theorem relativeBound {U : Matrix2}
    (hu : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : ‖U‖ ≤ 1 := by
  refine (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2 fun i j => ?_
  have hR := congrArg (fun M : Matrix2 => (M i i).re)
    (Unitary.mul_star_self_of_mem hu.1)
  have hS : ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_conj', ← Complex.ofReal_pow] using hR
  fin_cases j
  · change ‖U i 0‖ ≤ 1
    nlinarith [sq_nonneg (‖U i 0‖ - 1), sq_nonneg ‖U i 1‖]
  · change ‖U i 1‖ ≤ 1
    nlinarith [sq_nonneg (‖U i 1‖ - 1), sq_nonneg ‖U i 0‖]

private theorem localSmooth {O : Set V} {U : V → Matrix2}
    (h : ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => U)) :
    ContDiffOn ℝ 1 U O := by
  intro z hz
  obtain ⟨W, hw, hzw, hu⟩ := (h z hz).1
  exact ((hu 0).contDiffAt (hw.mem_nhds hzw)).contDiffWithinAt

private theorem productRow {a b : V → Matrix2} {z : V}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : V) :
    fderiv ℝ (fun y => a y * b y) z v =
      a z * fderiv ℝ b z v + fderiv ℝ a z v * b z := by
  have ht : HasFDerivAt (fun y => matrixProduct (a y))
      (matrixProduct.comp (fderiv ℝ a z)) z :=
    matrixProduct.hasFDerivAt.comp z ha.hasFDerivAt
  change fderiv ℝ (fun y => matrixProduct (a y) (b y)) z v = _
  rw [(ht.clm_apply hb.hasFDerivAt).fderiv]
  rfl

private theorem cancelCommonRow (A Y Z dA dY dZ b c f : Matrix2)
    (hu : Y * star Y = 1) (ha : A * Y = Z)
    (hd : A * dY + dA * Y = dZ)
    (hy : dY + b * Y = Y * f) (hz : dZ + c * Z = Z * f) :
    dA = A * b - c * A := by
  have h : dA * Y = (A * b - c * A) * Y := by
    calc
      dA * Y = dZ - A * dY := by rw [← hd]; abel
      _ = (Z * f - c * Z) - A * (Y * f - b * Y) := by
        rw [← hz, ← hy, add_sub_cancel_right, add_sub_cancel_right]
      _ = _ := by
        rw [mul_sub A, ← mul_assoc A Y f, ha, sub_mul, mul_assoc A b Y,
          mul_assoc c A Y, ha]
        abel
  have h' := congrArg (fun X : Matrix2 => X * star Y) h
  simpa only [mul_assoc, hu, mul_one] using h'

private theorem relativeRows {O : Set V} (ho : IsOpen O)
    (Y Z A : ℕ → V → Matrix2) (b c f : Fin 4 → ℕ → V → Matrix2)
    (hy : ∀ n, ContDiffOn ℝ 1 (Y n) O)
    (ha : ∀ n, ContDiffOn ℝ 1 (A n) O)
    (hu : ∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (he : ∀ n, ∀ z ∈ O, A n z * Y n z = Z n z)
    (hrow : ∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * Y n z =
        Y n z * f i n z ∧
      fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Z n z =
        Z n z * f i n z) :
    ∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ)) =
        A n z * b i n z - c i n z * A n z := by
  intro n z hz i
  have hg : (fun w => A n w * Y n w) =ᶠ[𝓝 z] Z n := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact he n w hw
  have hda := ((ha n).contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero
  have hdy := ((hy n).contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero
  have hp := productRow hda hdy (EuclideanSpace.single i (1 : ℝ))
  rw [hg.fderiv_eq] at hp
  exact cancelCommonRow _ _ _ _ _ _ _ _ _
    (Unitary.mul_star_self_of_mem (hu n z hz).1) (he n z hz) hp.symm
    (hrow n z hz i).1 (hrow n z hz i).2

private theorem identityPull (g : Fin 4 → Matrix2) (z : V) (i : Fin 4) :
    (∑ j : Fin 4, (fderiv ℝ (fun u : V => u) z
      (EuclideanSpace.single i (1 : ℝ))).ofLp j • g j) = g i := by
  rw [fderiv_fun_id]
  change (∑ j : Fin 4, (EuclideanSpace.single i (1 : ℝ)).ofLp j • g j) = g i
  simp [PiLp.single_apply]

private theorem strongRelative {O : Set V} (ho : IsOpen O)
    (hsub : O ⊆ Metric.ball (0 : V) 1)
    (A : ℕ → V → Matrix2) (b c : Fin 4 → ℕ → V → Matrix2)
    (hread : ∀ z ∈ O, ∀ i, StrongReadAt 3 z (b i) ∧ StrongReadAt 3 z (c i))
    (hs : ∀ n, ContDiffOn ℝ 1 (A n) O)
    (hd : ∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ)) =
        A n z * b i n z - c i n z * A n z)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖A n z‖ ≤ B)
    (θ : ℕ → ℕ) (ht : Tendsto θ atTop atTop)
    (hc : ∀ z ∈ O, CauchySeq (fun n => A (θ n) z)) :
    ∀ z ∈ O, StrongWithRowsAt 3 z (A ∘ θ) := by
  intro x hx
  let F := OpenPartialHomeomorph.refl V
  let I := ContinuousLinearMap.id ℝ Matrix2
  let left := fun i n => c i (θ n)
  let right := fun i n => b i (θ n)
  have hl : ∀ i, StrongReadAt 3 x (left i) :=
    fun i => reindexRead (hread x hx i).2 θ (Or.inr ht)
  have hr : ∀ i, StrongReadAt 3 (F x) (right i) :=
    fun i => reindexRead (hread x hx i).1 θ (Or.inr ht)
  obtain ⟨B, hB, bound⟩ := hb
  have hF : ContDiffOn ℝ ∞ F F.source := contDiffOn_id
  have hinv : ContDiffOn ℝ ∞ F.symm F.target := contDiffOn_id
  have hsrc : O ⊆ F.source := subset_univ O
  refine (the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition
    3 x (hsub hx)).2 I F O (fun _ => I) (fun _ _ => 0) left right (A ∘ θ)
      hF hinv ho hx hsrc contDiffOn_const (fun _ => contDiffOn_const)
      hl hr (fun n => hs (θ n)) ⟨B, hB, fun n => bound (θ n)⟩ hc ?_
  filter_upwards [ho.mem_nhds hx] with z hz
  intro n i
  change fderiv ℝ (A (θ n)) z (EuclideanSpace.single i (1 : ℝ)) =
    A (θ n) z * ((∑ j : Fin 4, (fderiv ℝ (fun u : V => u) z
      (EuclideanSpace.single i (1 : ℝ))).ofLp j • b j (θ n) z) + 0) -
      c i (θ n) z * A (θ n) z
  rw [identityPull (fun j => b j (θ n) z) z i, add_zero]
  exact hd (θ n) z hz i

theorem two_local_readings_of_one_connection_have_a_strong_relative_transition :
  ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Y Z : ℕ → V → Matrix2) (b c f : Fin 4 → ℕ → V → Matrix2),
    (∀ z ∈ O, ∀ i, StrongReadAt 3 z (b i) ∧ StrongReadAt 3 z (c i)) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n) ∧
      StrongWithRowsAt 3 z (fun _ => Z n)) →
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * Y n z =
        Y n z * f i n z ∧
      fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Z n z =
        Z n z * f i n z) →
    let A := fun n z => Z n z * star (Y n z)
    (∀ n, ContDiffOn ℝ 1 (A n) O) ∧
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      A n z * Y n z = Z n z) ∧
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ)) =
        A n z * b i n z - c i n z * A n z) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖A n z‖ ≤ B) ∧
    ∀ θ : ℕ → ℕ, Tendsto θ atTop atTop →
      (∀ z ∈ O, CauchySeq (fun n => A (θ n) z)) →
      ∀ z ∈ O, StrongWithRowsAt 3 z (A ∘ θ) := by
  intro O ho hsub Y Z b c f hread hfix hu hrow A
  have hy : ∀ n, ContDiffOn ℝ 1 (Y n) O :=
    fun n => localSmooth (fun z hz => (hfix n z hz).1)
  have hz : ∀ n, ContDiffOn ℝ 1 (Z n) O :=
    fun n => localSmooth (fun z h => (hfix n z h).2)
  have ha : ∀ n, ContDiffOn ℝ 1 (A n) O := by
    intro n
    let S := (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap
    exact (matrixProduct.contDiff.comp_contDiffOn (hz n)).clm_apply
      (S.contDiff.comp_contDiffOn (hy n))
  have hunit : ∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      A n z * Y n z = Z n z := by
    intro n z h
    obtain ⟨hY, hZ⟩ := hu n z h
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨Y n z, hY⟩
    refine ⟨(Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem hZ (star U).property, ?_⟩
    change Z n z * star (Y n z) * Y n z = Z n z
    rw [mul_assoc, Unitary.star_mul_self_of_mem hY.1, mul_one]
  have hd := relativeRows ho Y Z A b c f hy ha (fun n z h => (hu n z h).1)
    (fun n z h => (hunit n z h).2) hrow
  have hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖A n z‖ ≤ B :=
    ⟨1, zero_le_one, fun n z h => relativeBound (hunit n z h).1⟩
  exact ⟨ha, hunit, hd, hb, strongRelative ho hsub A b c hread ha hd hb⟩

private theorem checkedExpected :
  ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Y Z : ℕ → V → Matrix2) (b c f : Fin 4 → ℕ → V → Matrix2),
    (∀ z ∈ O, ∀ i, StrongReadAt 3 z (b i) ∧ StrongReadAt 3 z (c i)) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n) ∧
      StrongWithRowsAt 3 z (fun _ => Z n)) →
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * Y n z =
        Y n z * f i n z ∧
      fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Z n z =
        Z n z * f i n z) →
    let A := fun n z => Z n z * star (Y n z)
    (∀ n, ContDiffOn ℝ 1 (A n) O) ∧
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      A n z * Y n z = Z n z) ∧
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ)) =
        A n z * b i n z - c i n z * A n z) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖A n z‖ ≤ B) ∧
    ∀ θ : ℕ → ℕ, Tendsto θ atTop atTop →
      (∀ z ∈ O, CauchySeq (fun n => A (θ n) z)) →
      ∀ z ∈ O, StrongWithRowsAt 3 z (A ∘ θ) := two_local_readings_of_one_connection_have_a_strong_relative_transition

end KnotHolonomy.ProofExecution20261113.OriginalTwoLocalReadingsOfOneConnectionHaveAStrongRelativeTransition
