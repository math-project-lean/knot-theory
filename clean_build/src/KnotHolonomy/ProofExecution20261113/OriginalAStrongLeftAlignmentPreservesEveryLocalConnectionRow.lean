import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

namespace KnotHolonomy.ProofExecution20261113.OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow

private def asContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] E) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private def matrixProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * B)
    (fun A B C => add_mul A B C) (fun r A B => smul_mul_assoc r A B)
    (fun A B C => mul_add A B C) (fun r A B => mul_smul_comm r A B))

private theorem repeatRead {k : ℕ} {x : V} {A : ℕ → V → Matrix2}
    (ha : StrongReadAt k x A) (m : ℕ) :
    StrongReadAt k x (fun _ => A m) := by
  intro L
  obtain ⟨r, hr, hsub, hc, ⟨B, hB, hb⟩, _, u, hu, _⟩ := ha L
  exact ⟨r, hr, hsub, fun _ => hc m, ⟨B, hB, fun _ => hb m⟩,
    fun _ _ => cauchySeq_const _, fun _ => u m, fun _ => hu m,
    fun _ _ => cauchySeq_const _⟩

private theorem repeatRows {k : ℕ} {x : V} {A : ℕ → V → Matrix2}
    (ha : StrongWithRowsAt k x A) (m : ℕ) :
    StrongWithRowsAt k x (fun _ => A m) := by
  obtain ⟨⟨D, hD, hx, hd⟩, hs, hr⟩ := ha
  exact ⟨⟨D, hD, hx, fun _ => hd m⟩, repeatRead hs m,
    fun i => repeatRead (hr i) m⟩

private theorem differentiableRow {k : ℕ} {x : V} {A : ℕ → V → Matrix2}
    (ha : StrongWithRowsAt k x A) (m : ℕ) : DifferentiableAt ℝ (A m) x := by
  obtain ⟨D, hD, hx, hd⟩ := ha.1
  exact ((hd m).contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero

private theorem linearRows {k : ℕ} {x : V} {A : ℕ → V → Matrix2}
    (hx : x ∈ Metric.ball (0 : V) 1)
    (L : Matrix2 →L[ℝ] Matrix2) (ha : StrongWithRowsAt k x A) :
    StrongWithRowsAt k x (fun n z => L (A n z)) := by
  obtain ⟨D, hD, hxD, hd⟩ := ha.1
  obtain ⟨_, _, high, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      (k+1) x hx
  obtain ⟨congrRead, _, low, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx
  refine ⟨⟨D, hD, hxD, fun n => L.contDiff.comp_contDiffOn (hd n)⟩,
    high L A ha.2.1, ?_⟩
  intro i
  refine congrRead _ _ (low L _ (ha.2.2 i)) ?_
  filter_upwards [hD.mem_nhds hxD] with z hz
  intro n
  have d : DifferentiableAt ℝ (A n) z :=
    ((hd n).contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero
  have dl : HasFDerivAt (fun y => L (A n y)) (L.comp (fderiv ℝ (A n) z)) z :=
    L.hasFDerivAt.comp z d.hasFDerivAt
  exact congrArg (fun T : V →L[ℝ] Matrix2 => T (EuclideanSpace.single i (1 : ℝ))) dl.fderiv.symm

private theorem mulRead {k : ℕ} {x : V} (hx : x ∈ Metric.ball (0 : V) 1)
    {A B : ℕ → V → Matrix2} (ha : StrongReadAt k x A) (hb : StrongReadAt k x B) :
    StrongReadAt k x (fun n z => A n z * B n z) := by
  obtain ⟨_, _, _, _, prod⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx
  exact prod A B univ (fun _ => matrixProduct) ha hb isOpen_univ (mem_univ _) contDiffOn_const

private theorem alignedCoefficient {k : ℕ} {x : V}
    (hx : x ∈ Metric.ball (0 : V) 1) {A c : ℕ → V → Matrix2}
    (ha : StrongWithRowsAt k x A)
    (hi : StrongWithRowsAt k x (fun n z => star (A n z)))
    (hc : StrongReadAt k x c) (i : Fin 4) :
    StrongReadAt k x (fun n z =>
      (A n z * c n z - fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ))) *
        star (A n z)) := by
  obtain ⟨lower, _, _⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      (k+1) x hx
  obtain ⟨_, pair, _⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      k x hx
  obtain ⟨_, _, lin, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx
  have a := lower A ha.2.1 k (Nat.le_succ k)
  have invA := lower _ hi.2.1 k (Nat.le_succ k)
  have ac := mulRead hx a hc
  have diff := lin
    (ContinuousLinearMap.fst ℝ Matrix2 Matrix2 - ContinuousLinearMap.snd ℝ Matrix2 Matrix2)
    _ (pair _ _ ac (ha.2.2 i))
  exact mulRead hx diff invA

private theorem productDerivative {a y : V → Matrix2} {z : V}
    (ha : DifferentiableAt ℝ a z) (hy : DifferentiableAt ℝ y z) (v : V) :
    fderiv ℝ (fun w => a w * y w) z v =
      a z * fderiv ℝ y z v + fderiv ℝ a z v * y z := by
  have ht : HasFDerivAt (fun w => matrixProduct (a w))
      (matrixProduct.comp (fderiv ℝ a z)) z :=
    matrixProduct.hasFDerivAt.comp z ha.hasFDerivAt
  change fderiv ℝ (fun w => matrixProduct (a w) (y w)) z v = _
  rw [(ht.clm_apply hy.hasFDerivAt).fderiv]
  rfl

private theorem alignedEquation {a y : V → Matrix2} {z v : V} {c f : Matrix2}
    (ha : DifferentiableAt ℝ a z) (hy : DifferentiableAt ℝ y z)
    (hu : a z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (he : fderiv ℝ y z v + c * y z = y z * f) :
    fderiv ℝ (fun w => a w * y w) z v +
        (a z * c - fderiv ℝ a z v) * star (a z) * (a z * y z) =
      a z * y z * f := by
  have inv : star (a z) * a z = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hu).1
  have cancel : (a z * c - fderiv ℝ a z v) * star (a z) * (a z * y z) =
      a z * (c * y z) - fderiv ℝ a z v * y z := by
    rw [mul_assoc _ (star (a z)), ← mul_assoc (star (a z)), inv, one_mul,
      sub_mul, mul_assoc]
  rw [productDerivative ha hy, cancel, add_assoc, add_comm (fderiv ℝ a z v * y z), sub_add_cancel, ← mul_add, he, mul_assoc]

theorem a_strong_left_alignment_preserves_every_local_connection_row :
  ∀ (k : ℕ) (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (A Y : ℕ → V → Matrix2) (c f : Fin 4 → ℕ → V → Matrix2),
    (∀ z ∈ O, StrongWithRowsAt k z A) →
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => Y n)) →
    (∀ z ∈ O, ∀ i, StrongReadAt k z (c i)) →
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Y n z =
        Y n z * f i n z) →
    let U := fun n z => A n z * Y n z
    let b := fun (i : Fin 4) n z =>
      (A n z * c i n z - fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ))) *
        star (A n z)
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => U n)) ∧
    (∀ z ∈ O, ∀ i, StrongReadAt k z (b i)) ∧
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (U n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * U n z =
        U n z * f i n z) ∧
    (∀ z ∈ O, StrongWithRowsAt k z (fun n x => star (A n x))) ∧
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  intro k O _hO hsub A Y c f ha hu hy hc he U b
  have hstar : ∀ z ∈ O, StrongWithRowsAt k z (fun n x => star (A n x)) := by
    intro z hz
    exact linearRows (hsub hz)
      (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap (ha z hz)
  refine ⟨?_, ?_, ?_, hstar, ?_⟩
  · intro n z hz
    obtain ⟨_, _, _, product, _⟩ :=
      the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
        k z (hsub hz)
    exact product _ _ matrixProduct (repeatRows (ha z hz) n) (hy n z hz)
  · intro z hz i
    exact alignedCoefficient (hsub hz) (ha z hz) (hstar z hz) (hc z hz i) i
  · intro n z hz i
    have dy : DifferentiableAt ℝ (Y n) z := differentiableRow (hy n z hz) 0
    exact alignedEquation (differentiableRow (ha z hz) n) dy (hu n z hz) (he n z hz i)
  · intro n z hz hY
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem (hu n z hz) hY

private theorem checkedExpected :
  ∀ (k : ℕ) (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (A Y : ℕ → V → Matrix2) (c f : Fin 4 → ℕ → V → Matrix2),
    (∀ z ∈ O, StrongWithRowsAt k z A) →
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => Y n)) →
    (∀ z ∈ O, ∀ i, StrongReadAt k z (c i)) →
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Y n z =
        Y n z * f i n z) →
    let U := fun n z => A n z * Y n z
    let b := fun (i : Fin 4) n z =>
      (A n z * c i n z - fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ))) *
        star (A n z)
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => U n)) ∧
    (∀ z ∈ O, ∀ i, StrongReadAt k z (b i)) ∧
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (U n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * U n z =
        U n z * f i n z) ∧
    (∀ z ∈ O, StrongWithRowsAt k z (fun n x => star (A n x))) ∧
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) := a_strong_left_alignment_preserves_every_local_connection_row

end KnotHolonomy.ProofExecution20261113.OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow
