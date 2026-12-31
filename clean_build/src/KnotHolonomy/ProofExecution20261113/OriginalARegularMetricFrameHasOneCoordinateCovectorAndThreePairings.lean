import KnotHolonomy.ProofExecution20261113.OriginalOnlyOneFrameDeterminantEntersTheRegularScalarMoment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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

namespace KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

open private change_of_frame from
  KnotHolonomy.ProofExecution20261113.OriginalOnlyOneFrameDeterminantEntersTheRegularScalarMoment
open private orientedTriple from
  KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative

/- The column index records the input frame vector. Thus the same array
   transports a vector by left multiplication and reads a covector by
   multiplication with the transpose. -/
private def frameColumns (F : Fin 4 → Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => (F k).ofLp i

private def coordinates (D : Matrix (Fin 4) (Fin 4) ℝ) (y : Model 4) : Fin 4 → ℝ :=
  fun i => ∑ k : Fin 4, D⁻¹ k i * y k

/- No independent nonsingularity assumption is needed for either matrix.
   First obtain both cancellations for D. These give two different
   factorizations, used respectively in the bound and the pairing. -/
private theorem inverse_identities
    (D A : Matrix (Fin 4) (Fin 4) ℝ) (h : Dᵀ * A * D = 1) :
    D⁻¹ * D = 1 ∧ A = (D⁻¹)ᵀ * D⁻¹ ∧ A⁻¹ = D * Dᵀ := by
  have hcandidate : D⁻¹ = Dᵀ * A := Matrix.inv_eq_left_inv h
  have hleft : D⁻¹ * D = 1 := by
    rw [hcandidate, h]
  have hright : D * D⁻¹ = 1 := mul_eq_one_comm.mp hleft
  have htranspose : (D⁻¹)ᵀ * Dᵀ = 1 := by
    rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
  have hmetric : A = (D⁻¹)ᵀ * D⁻¹ := by
    calc
      A = 1 * A := by rw [Matrix.one_mul]
      _ = ((D⁻¹)ᵀ * Dᵀ) * A := congrArg (· * A) htranspose.symm
      _ = (D⁻¹)ᵀ * (Dᵀ * A) := by rw [Matrix.mul_assoc]
      _ = (D⁻¹)ᵀ * D⁻¹ := congrArg ((D⁻¹)ᵀ * ·) hcandidate.symm
  have hdual : (D * Dᵀ) * A = 1 := by
    rw [Matrix.mul_assoc, ← hcandidate, hright]
  exact ⟨hleft, hmetric, Matrix.inv_eq_left_inv hdual⟩

/- Expressing y back in the original frame is a left cancellation,
   transposed. In particular this operation uses no matrix symmetry
   hypothesis on the frame itself. -/
private theorem recover_frame_values
    (D : Matrix (Fin 4) (Fin 4) ℝ) (hleft : D⁻¹ * D = 1) (y : Model 4) :
    ∀ k : Fin 4, (∑ i : Fin 4, D i k * coordinates D y i) = y k := by
  have hT : Dᵀ * (D⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hleft, Matrix.transpose_one]
  have hvec : Dᵀ *ᵥ coordinates D y = y.ofLp := by
    change Dᵀ *ᵥ ((D⁻¹)ᵀ *ᵥ y.ofLp) = y.ofLp
    rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  intro k
  exact congrFun hvec k

/- A coordinate covector is evaluated on the fixed Euclidean basis first.
   Its evaluation on arbitrary columns then follows by linearity. This also
   gives the expansion for a test covector with no smoothness assumptions. -/
private theorem expand_test_covector
    (F : Fin 4 → Model 4) (h : Model 4 →L[ℝ] ℝ) (k : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    h (F k) = ∑ i : Fin 4, frameColumns F i k * h (b i) := by
  intro b
  have hsum : (∑ i : Fin 4, frameColumns F i k • b i) = F k := by
    change (∑ i : Fin 4, (F k) i • b i) = F k
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (F k)
  calc
    h (F k) = h (∑ i : Fin 4, frameColumns F i k • b i) :=
      congrArg h hsum.symm
    _ = ∑ i : Fin 4, h (frameColumns F i k • b i) := map_sum h _ _
    _ = ∑ i : Fin 4, frameColumns F i k * h (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]

private theorem realize_covector
    (F : Fin 4 → Model 4)
    (hleft : (frameColumns F)⁻¹ * frameColumns F = 1) (y : Model 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let Y := coordinates (frameColumns F) y;
    ∃ L : Model 4 →L[ℝ] ℝ, (∀ i, L (b i) = Y i) ∧ (∀ i, L (F i) = y i) := by
  intro b Y
  let v : Model 4 := WithLp.toLp 2 Y
  let L : Model 4 →L[ℝ] ℝ := innerSL ℝ v
  have hb (i : Fin 4) : L (b i) = Y i := by
    change innerSL ℝ v (EuclideanSpace.basisFun (Fin 4) ℝ i) = v i
    simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  refine ⟨L, hb, ?_⟩
  intro k
  calc
    L (F k) = ∑ i : Fin 4, frameColumns F i k * L (b i) :=
      expand_test_covector F L k
    _ = ∑ i : Fin 4, frameColumns F i k * Y i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hb]
    _ = y k := recover_frame_values (frameColumns F) hleft y k

/- The square sum is taken down one column of the inverse. The resulting
   constant is exactly the diagonal of the chart metric. -/
private theorem inverse_column_energy
    (D A : Matrix (Fin 4) (Fin 4) ℝ)
    (hmetric : A = (D⁻¹)ᵀ * D⁻¹) (i : Fin 4) :
    (∑ k : Fin 4, (D⁻¹ k i) ^ 2) = A i i := by
  calc
    (∑ k : Fin 4, (D⁻¹ k i) ^ 2) =
        ∑ k : Fin 4, (D⁻¹)ᵀ i k * D⁻¹ k i := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.transpose_apply, pow_two]
    _ = ((D⁻¹)ᵀ * D⁻¹) i i := by rw [Matrix.mul_apply]
    _ = A i i := by rw [← hmetric]

private theorem coordinate_bound
    (D A : Matrix (Fin 4) (Fin 4) ℝ)
    (hmetric : A = (D⁻¹)ᵀ * D⁻¹) (y : Model 4) (i : Fin 4) :
    (coordinates D y i) ^ 2 ≤ A i i * ‖y‖ ^ 2 := by
  calc
    (coordinates D y i) ^ 2 ≤
        (∑ k : Fin 4, (D⁻¹ k i) ^ 2) * (∑ k : Fin 4, (y k) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => D⁻¹ k i) (fun k => y k)
    _ = A i i * ‖y‖ ^ 2 := by
      rw [inverse_column_energy D A hmetric i, EuclideanSpace.real_norm_sq_eq]

/- Raising the coordinate covector first recovers the input components,
   then pushes those components through the frame columns. This identifies
   the row of A⁻¹ acting on Y for every chart index. -/
private theorem raised_coordinates
    (D A : Matrix (Fin 4) (Fin 4) ℝ)
    (hdual : A⁻¹ = D * Dᵀ) (y : Model 4)
    (hread : ∀ k : Fin 4, (∑ i : Fin 4, D i k * coordinates D y i) = y k)
    (i : Fin 4) :
    (∑ j : Fin 4, A⁻¹ i j * coordinates D y j) =
      ∑ k : Fin 4, D i k * y k := by
  have hcomponents : Dᵀ *ᵥ coordinates D y = y.ofLp := by
    funext k
    exact hread k
  have hraised : A⁻¹ *ᵥ coordinates D y = D *ᵥ y.ofLp := by
    calc
      A⁻¹ *ᵥ coordinates D y = (D * Dᵀ) *ᵥ coordinates D y := by rw [hdual]
      _ = D *ᵥ (Dᵀ *ᵥ coordinates D y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = D *ᵥ y.ofLp := by rw [hcomponents]
  exact congrFun hraised i

private theorem real_coordinate_inner (y t : Model 4) :
    ⟪y, t⟫_ℝ = ∑ k : Fin 4, y k * t k := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/- Move the test out of the frame sum before inserting A⁻¹. This leaves
   the free index of h in the first slot of the inverse metric. -/
private theorem test_on_columns
    (F : Fin 4 → Model 4) (y : Model 4) (h : Model 4 →L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ⟪y, (WithLp.toLp 2 (fun k => h (F k)) : Model 4)⟫_ℝ =
      ∑ i : Fin 4, (∑ k : Fin 4, frameColumns F i k * y k) * h (b i) := by
  intro b
  calc
    ⟪y, (WithLp.toLp 2 (fun k => h (F k)) : Model 4)⟫_ℝ =
        ∑ k : Fin 4, y k * h (F k) :=
      real_coordinate_inner y (WithLp.toLp 2 (fun k => h (F k)))
    _ = ∑ k : Fin 4, ∑ i : Fin 4, (frameColumns F i k * y k) * h (b i) := by
      apply Finset.sum_congr rfl
      intro k _
      have hexpand : h (F k) = ∑ i : Fin 4, frameColumns F i k * h (b i) :=
        expand_test_covector F h k
      rw [hexpand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, mul_comm (y k)]
    _ = ∑ i : Fin 4, ∑ k : Fin 4, (frameColumns F i k * y k) * h (b i) :=
      Finset.sum_comm
    _ = ∑ i : Fin 4, (∑ k : Fin 4, frameColumns F i k * y k) * h (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]

private theorem inverse_metric_pairing
    (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hleft : (frameColumns F)⁻¹ * frameColumns F = 1)
    (hdual : A⁻¹ = frameColumns F * (frameColumns F)ᵀ)
    (y : Model 4) (h : Model 4 →L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let Y := coordinates (frameColumns F) y;
    ⟪y, (WithLp.toLp 2 (fun i => h (F i)) : Model 4)⟫_ℝ =
      ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i) := by
  intro b Y
  have hread := recover_frame_values (frameColumns F) hleft y
  calc
    _ = ∑ i : Fin 4, (∑ k : Fin 4, frameColumns F i k * y k) * h (b i) :=
      test_on_columns F y h
    _ = ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hrow : (∑ j : Fin 4, A⁻¹ i j * Y j) =
          ∑ k : Fin 4, frameColumns F i k * y k :=
        raised_coordinates (frameColumns F) A hdual y hread i
      rw [← hrow, Finset.sum_mul]

/- The order of the three arguments comes from the original cyclic
   derivative. The same L is used on both sides of change_of_frame. -/
private theorem alternating_pairing
    (F : Fin 4 → Model 4) (y : Model 4) (Y : Fin 4 → ℝ)
    (L : Model 4 →L[ℝ] ℝ)
    (hb : ∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = Y i)
    (hf : ∀ i, L (F i) = y i)
    (R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ i : Fin 4, y i * R (orientedTriple F i)) =
      Matrix.det (frameColumns F) *
        (∑ i : Fin 4, Y i * R (orientedTriple b i)) := by
  intro b
  have hsource :
      (∑ i : Fin 4, y i * R (orientedTriple F i)) =
        ∑ i : Fin 4, L (F i) * R (orientedTriple F i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hf]
  have htarget :
      (∑ i : Fin 4, L (b i) * R (orientedTriple b i)) =
        ∑ i : Fin 4, Y i * R (orientedTriple b i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : L (b i) = Y i := hb i
    rw [hi]
  calc
    (∑ i : Fin 4, y i * R (orientedTriple F i)) =
        ∑ i : Fin 4, L (F i) * R (orientedTriple F i) := hsource
    _ = Matrix.det (frameColumns F) *
        (∑ i : Fin 4, L (b i) * R (orientedTriple b i)) :=
      change_of_frame L R F
    _ = Matrix.det (frameColumns F) *
        (∑ i : Fin 4, Y i * R (orientedTriple b i)) :=
      congrArg (Matrix.det (frameColumns F) * ·) htarget

/-- In a metric frame, the inverse transpose determines a single continuous
    covector. Its chart values satisfy a diagonal estimate, pair against
    tests using the inverse metric, and transform the oriented three-form
    moment using the signed determinant of the same frame. -/
theorem a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let c : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (c i)];
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    ∀ y : Model 4,
      let Y := fun i : Fin 4 => ∑ k : Fin 4, D⁻¹ k i * y k;
      ∃ L : Model 4 →L[ℝ] ℝ,
        (∀ i, L (b i) = Y i) ∧ (∀ i, L (F i) = y i) ∧
        (∀ i, (Y i) ^ 2 ≤ A i i * ‖y‖ ^ 2) ∧
        (∀ h : Model 4 →L[ℝ] ℝ,
          ⟪y, (WithLp.toLp 2 (fun i => h (F i)) : Model 4)⟫_ℝ =
            ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i)) ∧
        ∀ R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ,
          (∑ i : Fin 4, y i * W R F i) =
            Matrix.det D * (∑ i : Fin 4, Y i * W R b i) := by
  intro b a d c W F A D hGram y Y
  obtain ⟨hleft, hmetric, hdual⟩ := inverse_identities D A hGram
  obtain ⟨L, hb, hf⟩ := realize_covector F hleft y
  have hbound (i : Fin 4) : (Y i) ^ 2 ≤ A i i * ‖y‖ ^ 2 :=
    coordinate_bound D A hmetric y i
  have hpair (h : Model 4 →L[ℝ] ℝ) :
      ⟪y, (WithLp.toLp 2 (fun i => h (F i)) : Model 4)⟫_ℝ =
        ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i) :=
    inverse_metric_pairing F A hleft hdual y h
  refine ⟨L, hb, hf, hbound, hpair, ?_⟩
  intro R
  exact alternating_pairing F y Y L hb hf R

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
    ∀ y : Model 4,
      let Y := fun i : Fin 4 => ∑ k : Fin 4, D⁻¹ k i * y k;
      ∃ L : Model 4 →L[ℝ] ℝ,
        (∀ i, L (b i) = Y i) ∧ (∀ i, L (F i) = y i) ∧
        (∀ i, (Y i) ^ 2 ≤ A i i * ‖y‖ ^ 2) ∧
        (∀ h : Model 4 →L[ℝ] ℝ,
          ⟪y, (WithLp.toLp 2 (fun i => h (F i)) : Model 4)⟫_ℝ =
            ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * Y j * h (b i)) ∧
        ∀ R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ,
          (∑ i : Fin 4, y i * W R F i) =
            Matrix.det D * (∑ i : Fin 4, Y i * W R b i) := a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings

end KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
