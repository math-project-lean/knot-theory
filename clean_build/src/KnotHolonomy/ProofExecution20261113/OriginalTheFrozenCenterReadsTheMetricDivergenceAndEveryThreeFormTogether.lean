import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFrozenCenterReadsTheMetricDivergenceAndEveryThreeFormTogether

open private inverse_identities expand_test_covector from
  KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

/- The column matrix is frozen at a single point. The inverse metric
   supplied at that point is D Dᵀ. In particular the identity below is
   obtained before introducing any varying matrix or density. -/
private theorem cancel_center_metric
    (D A : Matrix (Fin 4) (Fin 4) ℝ)
    (hleft : D⁻¹ * D = 1)
    (hdual : A⁻¹ = D * Dᵀ) :
    D⁻¹ * A⁻¹ * (D⁻¹)ᵀ = 1 := by
  have htrans : Dᵀ * (D⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hleft, Matrix.transpose_one]
  calc
    D⁻¹ * A⁻¹ * (D⁻¹)ᵀ = D⁻¹ * (D * Dᵀ) * (D⁻¹)ᵀ := by
      rw [hdual]
    _ = (D⁻¹ * D) * Dᵀ * (D⁻¹)ᵀ := by
      rw [← Matrix.mul_assoc D⁻¹ D Dᵀ]
    _ = Dᵀ * (D⁻¹)ᵀ := by
      rw [hleft, Matrix.one_mul]
    _ = 1 := htrans

private theorem normalized_center_entries
    (D A : Matrix (Fin 4) (Fin 4) ℝ)
    (ρ₀ : ℝ) (hvol : |D.det| * ρ₀ = 1)
    (hcenter : D⁻¹ * A⁻¹ * (D⁻¹)ᵀ = 1)
    (i j : Fin 4) :
    |D.det| * ρ₀ * (D⁻¹ * A⁻¹ * (D⁻¹)ᵀ) j i =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [hvol, one_mul, hcenter]
  change (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ i j = _
  rw [Matrix.transpose_one]

/- Read a chart covector Y on the columns. Recovering Y uses the
   transpose of the right inverse, in contrast to the center calculation
   above, which only uses the left inverse. -/
private theorem undo_column_reading
    (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hright : D * D⁻¹ = 1)
    (Y : Fin 4 → ℝ) :
    (D⁻¹)ᵀ *ᵥ (Dᵀ *ᵥ Y) = Y := by
  have htrans : (D⁻¹)ᵀ * Dᵀ = 1 := by
    rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
  rw [Matrix.mulVec_mulVec, htrans, Matrix.one_mulVec]

private theorem recover_entries
    (D : Matrix (Fin 4) (Fin 4) ℝ)
    (Y Z : Fin 4 → ℝ)
    (hY : (D⁻¹)ᵀ *ᵥ Z = Y)
    (k : Fin 4) :
    (∑ i, D⁻¹ i k * Z i) = Y k :=
  congrFun hY k

/- In the coefficient array the first index belongs to the input
   covector. The test covector is evaluated on the second index. Keep
   this convention when extracting the density and reordering the sum. -/
private theorem collect_one_input
    (B : Matrix (Fin 4) (Fin 4) ℝ)
    (Z T : Fin 4 → ℝ) (w : ℝ) (i : Fin 4) :
    Z i * (∑ j, w * B j i * T j) =
      w * (∑ j, B j i * Z i * T j) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem collect_output_rows
    (B : Matrix (Fin 4) (Fin 4) ℝ)
    (Z T : Fin 4 → ℝ) :
    (∑ i, ∑ j, B j i * Z i * T j) = (B *ᵥ Z) ⬝ᵥ T := by
  calc
    (∑ i, ∑ j, B j i * Z i * T j) =
        ∑ j, ∑ i, B j i * Z i * T j := Finset.sum_comm
    _ = ∑ j, (∑ i, B j i * Z i) * T j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = (B *ᵥ Z) ⬝ᵥ T := rfl

private theorem weighted_contraction
    (B : Matrix (Fin 4) (Fin 4) ℝ)
    (Z T : Fin 4 → ℝ) (w : ℝ) :
    (∑ i, Z i * (∑ j, w * B j i * T j)) =
      w * ((B *ᵥ Z) ⬝ᵥ T) := by
  calc
    (∑ i, Z i * (∑ j, w * B j i * T j)) =
        ∑ i, w * (∑ j, B j i * Z i * T j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact collect_one_input B Z T w i
    _ = w * (∑ i, ∑ j, B j i * Z i * T j) := by
      rw [Finset.mul_sum]
    _ = w * ((B *ᵥ Z) ⬝ᵥ T) := by
      rw [collect_output_rows]

/- The varying inverse metric only acts after undoing the column
   reading. No relation between this matrix and the center metric
   is required, and no transpose of the varying matrix is taken. -/
private theorem raised_input
    (D B : Matrix (Fin 4) (Fin 4) ℝ)
    (Y Z : Fin 4 → ℝ)
    (hY : (D⁻¹)ᵀ *ᵥ Z = Y) :
    (D⁻¹ * B * (D⁻¹)ᵀ) *ᵥ Z = D⁻¹ *ᵥ (B *ᵥ Y) := by
  calc
    (D⁻¹ * B * (D⁻¹)ᵀ) *ᵥ Z =
        (D⁻¹ * B) *ᵥ ((D⁻¹)ᵀ *ᵥ Z) := by
      rw [Matrix.mulVec_mulVec]
    _ = (D⁻¹ * B) *ᵥ Y := by rw [hY]
    _ = D⁻¹ *ᵥ (B *ᵥ Y) := by rw [Matrix.mulVec_mulVec]

/- Evaluation on the frozen columns is dual to pushing the raised
   vector forward by D. The two operations cancel before expansion
   in the chart basis. -/
private theorem cancel_test_reading
    (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hright : D * D⁻¹ = 1)
    (V U : Fin 4 → ℝ) :
    (D⁻¹ *ᵥ V) ⬝ᵥ (Dᵀ *ᵥ U) = V ⬝ᵥ U := by
  calc
    (D⁻¹ *ᵥ V) ⬝ᵥ (Dᵀ *ᵥ U) =
        ((D⁻¹ *ᵥ V) ᵥ* Dᵀ) ⬝ᵥ U :=
      Matrix.dotProduct_mulVec _ _ _
    _ = (D *ᵥ (D⁻¹ *ᵥ V)) ⬝ᵥ U := by
      rw [Matrix.vecMul_transpose]
    _ = V ⬝ᵥ U := by
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]

private theorem chart_expansion
    (B : Matrix (Fin 4) (Fin 4) ℝ)
    (Y U : Fin 4 → ℝ) :
    (B *ᵥ Y) ⬝ᵥ U = ∑ i, ∑ j, B i j * Y j * U i := by
  change (∑ i, (∑ j, B i j * Y j) * U i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]

private theorem transport_contraction
    (D B : Matrix (Fin 4) (Fin 4) ℝ)
    (hright : D * D⁻¹ = 1)
    (Y Z U T : Fin 4 → ℝ)
    (hY : (D⁻¹)ᵀ *ᵥ Z = Y)
    (hT : T = Dᵀ *ᵥ U) :
    ((D⁻¹ * B * (D⁻¹)ᵀ) *ᵥ Z) ⬝ᵥ T =
      ∑ i, ∑ j, B i j * Y j * U i := by
  calc
    ((D⁻¹ * B * (D⁻¹)ᵀ) *ᵥ Z) ⬝ᵥ T =
        (D⁻¹ *ᵥ (B *ᵥ Y)) ⬝ᵥ (Dᵀ *ᵥ U) := by
      rw [raised_input D B Y Z hY, hT]
    _ = (B *ᵥ Y) ⬝ᵥ U :=
      cancel_test_reading D hright (B *ᵥ Y) U
    _ = ∑ i, ∑ j, B i j * Y j * U i :=
      chart_expansion B Y U

/- Specialize the algebra to the actual test covector. In particular,
   the frame argument here is F even when G is evaluated elsewhere. -/
private theorem read_test_on_frame
    (F : Fin 4 → Model 4) (h : Model 4 →L[ℝ] ℝ) :
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (fun j => h (F j)) = Dᵀ *ᵥ (fun i => h (b i)) := by
  intro D b
  funext j
  exact expand_test_covector F h j

private theorem divergence_on_frame
    (F : Fin 4 → Model 4)
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (ρ : ℝ) (h : Model 4 →L[ℝ] ℝ)
    (Y Z : Fin 4 → ℝ) :
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    D * D⁻¹ = 1 →
    (D⁻¹)ᵀ *ᵥ Z = Y →
    (∑ i, Z i * (∑ j, |D.det| * ρ *
        (D⁻¹ * G⁻¹ * (D⁻¹)ᵀ) j i * h (F j))) =
      |D.det| * (ρ * (∑ i, ∑ j, G⁻¹ i j * Y j * h (b i))) := by
  intro D b hright hY
  let U := fun i => h (b i)
  let T := fun j => h (F j)
  let B := D⁻¹ * G⁻¹ * (D⁻¹)ᵀ
  have hT : T = Dᵀ *ᵥ U := read_test_on_frame F h
  have hpair : (B *ᵥ Z) ⬝ᵥ T =
      ∑ i, ∑ j, G⁻¹ i j * Y j * U i :=
    transport_contraction D G⁻¹ hright Y Z U T hY hT
  calc
    (∑ i, Z i * (∑ j, |D.det| * ρ * B j i * T j)) =
        |D.det| * ρ * ((B *ᵥ Z) ⬝ᵥ T) :=
      weighted_contraction B Z T (|D.det| * ρ)
    _ = |D.det| * ρ * (∑ i, ∑ j, G⁻¹ i j * Y j * U i) := by
      rw [hpair]
    _ = |D.det| * (ρ * (∑ i, ∑ j, G⁻¹ i j * Y j * U i)) :=
      mul_assoc _ _ _

/- The three-form calculation uses the signed determinant. Supply the
   same column values to the frame theorem as a Euclidean vector, then
   identify the returned coordinate function with the original Y. -/
private theorem coordinate_identification
    (D : Matrix (Fin 4) (Fin 4) ℝ)
    (Y Z : Fin 4 → ℝ)
    (hY : (D⁻¹)ᵀ *ᵥ Z = Y) :
    let y : Model 4 := WithLp.toLp 2 Z;
    (fun k => ∑ i, D⁻¹ i k * y i) = Y := by
  intro y
  funext k
  exact recover_entries D Y Z hY k

private theorem transport_three_form
    (F : Fin 4 → Model 4)
    (A : Matrix (Fin 4) (Fin 4) ℝ)
    (Y Z : Fin 4 → ℝ)
    (R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let c : Fin 4 → Fin 4 := ![3,2,3,1];
    let row := fun (f : Fin 4 → Model 4) (i : Fin 4) =>
      R ![f (a i),f (d i),f (c i)];
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    (D⁻¹)ᵀ *ᵥ Z = Y →
    (∑ i, Z i * row F i) = D.det * (∑ i, Y i * row b i) := by
  intro b a d c row D hGram hY
  let y : Model 4 := WithLp.toLp 2 Z
  let recovered := fun k => ∑ i, D⁻¹ i k * y i
  have heq : recovered = Y := coordinate_identification D Y Z hY
  obtain ⟨_, _, _, _, _, hthree⟩ :=
    OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings.a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings
      F A hGram y
  calc
    (∑ i, Z i * row F i) =
        D.det * (∑ i, recovered i * row b i) := hthree R
    _ = D.det * (∑ i, Y i * row b i) := by rw [heq]

theorem the_frozen_center_reads_the_metric_divergence_and_every_three_form_together :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let c : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (c i)];
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    ∀ ρ₀ : ℝ, |D.det| * ρ₀ = 1 →
      let H := fun (G : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (i j : Fin 4) =>
        |D.det| * ρ * (D⁻¹ * G⁻¹ * (D⁻¹)ᵀ) j i;
      (∀ i j, H A ρ₀ i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ∧
      ∀ Y : Fin 4 → ℝ,
        let Z := fun i => ∑ k, D k i * Y k;
        (∀ k, (∑ i, D⁻¹ i k * Z i) = Y k) ∧
        (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (h : Model 4 →L[ℝ] ℝ),
          (∑ i, Z i * (∑ j, H G ρ i j * h (F j))) =
            |D.det| * (ρ * (∑ i, ∑ j, G⁻¹ i j * Y j * h (b i)))) ∧
        ∀ R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ,
          (∑ i, Z i * W R F i) = D.det * (∑ i, Y i * W R b i) := by
  intro b a d c W F A D hGram ρ₀ hvol H
  obtain ⟨hleft, _, hdual⟩ := inverse_identities D A hGram
  have hright : D * D⁻¹ = 1 := mul_eq_one_comm.mp hleft
  have hcenter : D⁻¹ * A⁻¹ * (D⁻¹)ᵀ = 1 :=
    cancel_center_metric D A hleft hdual
  refine ⟨normalized_center_entries D A ρ₀ hvol hcenter, ?_⟩
  intro Y Z
  have hY : (D⁻¹)ᵀ *ᵥ Z = Y := undo_column_reading D hright Y
  refine ⟨recover_entries D Y Z hY, ?_, ?_⟩
  · intro G ρ h
    exact divergence_on_frame F G ρ h Y Z hright hY
  · intro R
    exact transport_three_form F A Y Z R hGram hY

private theorem checkedExpected :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let c : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (c i)];
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    ∀ ρ₀ : ℝ, |D.det| * ρ₀ = 1 →
      let H := fun (G : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (i j : Fin 4) =>
        |D.det| * ρ * (D⁻¹ * G⁻¹ * (D⁻¹)ᵀ) j i;
      (∀ i j, H A ρ₀ i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ∧
      ∀ Y : Fin 4 → ℝ,
        let Z := fun i => ∑ k, D k i * Y k;
        (∀ k, (∑ i, D⁻¹ i k * Z i) = Y k) ∧
        (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (h : Model 4 →L[ℝ] ℝ),
          (∑ i, Z i * (∑ j, H G ρ i j * h (F j))) =
            |D.det| * (ρ * (∑ i, ∑ j, G⁻¹ i j * Y j * h (b i)))) ∧
        ∀ R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ,
          (∑ i, Z i * W R F i) = D.det * (∑ i, Y i * W R b i) := the_frozen_center_reads_the_metric_divergence_and_every_three_form_together

end KnotHolonomy.ProofExecution20261113.OriginalTheFrozenCenterReadsTheMetricDivergenceAndEveryThreeFormTogether
