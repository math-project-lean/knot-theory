import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSixActualTwoFormCoordinatesContractThroughTwoInverseMetricEntries

open private inverse_identities from
  KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

/- Keep the native orientation of the last three entries, including (3,1).
   The two signs cancel only after the evaluations have been multiplied. -/
private theorem native_order (h : Fin 4 → Fin 4 → ℝ) :
    (∑ k : Fin 6, h (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) =
      h 0 1 + h 0 2 + h 0 3 + h 2 3 + h 3 1 + h 1 2 := by
  rw [Fin.sum_univ_six]
  rfl

private theorem double_native_sum (h : Fin 4 → Fin 4 → ℝ)
    (diag : ∀ i, h i i = 0) (symm : ∀ i j, h i j = h j i) :
    (∑ i, ∑ j, h i j) =
      2 * ∑ k : Fin 6, h (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) := by
  rw [native_order]
  simp only [Fin.sum_univ_four, diag]
  rw [symm 1 0, symm 2 0, symm 3 0, symm 2 1, symm 1 3, symm 3 2]
  simp only [zero_add, add_zero]
  rw [two_mul]
  ac_rfl

private theorem reverse_slots
    (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (x y : Model 4) :
    T ![y,x] = -T ![x,y] := by
  have hs : (![x,y] : Fin 2 → Model 4) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  rw [← hs]
  exact T.map_swap (v := ![x,y]) (i := 0) (j := 1) (by decide)

private theorem product_count
    (F : Fin 4 → Model 4) (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :
    (∑ a : Fin 4, ∑ d : Fin 4, T ![F a,F d] * U ![F a,F d]) =
      2 * ∑ m : Fin 6,
        T ![F (ASDGeometry.pairFirst m),F (ASDGeometry.pairSecond m)] *
        U ![F (ASDGeometry.pairFirst m),F (ASDGeometry.pairSecond m)] := by
  refine double_native_sum (fun i j => T ![F i,F j] * U ![F i,F j]) ?_ ?_
  · intro i
    have hz : T ![F i,F i] = 0 :=
      T.map_eq_zero_of_eq ![F i,F i] (i := 0) (j := 1) rfl (by decide)
    rw [hz, zero_mul]
  · intro i j
    rw [reverse_slots T (F i) (F j), reverse_slots U (F i) (F j), neg_mul_neg]

private def readSix
    (F : Fin 4 → Model 4) (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun m =>
    T ![F (ASDGeometry.pairFirst m),F (ASDGeometry.pairSecond m)]

private theorem native_pairing
    (F : Fin 4 → Model 4) (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :
    ⟪readSix F T, readSix F U⟫_ℝ =
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ d : Fin 4, T ![F a,F d] * U ![F a,F d] := by
  rw [product_count, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_mul]
  have hi (x y : EuclideanSpace ℝ (Fin 6)) :
      ⟪x, y⟫_ℝ = ∑ i : Fin 6, x i * y i := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  exact hi (readSix F T) (readSix F U)

/- A single covector identity suffices for both slots. A frame vector is
   expanded in the fixed Euclidean basis, with no orthogonality in that
   Euclidean metric required of F. -/
private def colMatrix (F : Fin 4 → Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i a => (F a).ofLp i

private theorem expand_linear
    (F : Fin 4 → Model 4) (u : Model 4 →ₗ[ℝ] ℝ) (a : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    u (F a) = ∑ i : Fin 4, colMatrix F i a * u (b i) := by
  intro b
  have hs : (∑ i : Fin 4, colMatrix F i a • b i) = F a := by
    change (∑ i : Fin 4, (F a) i • b i) = F a
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (F a)
  calc
    u (F a) = u (∑ i : Fin 4, colMatrix F i a • b i) := congrArg u hs.symm
    _ = ∑ i : Fin 4, u (colMatrix F i a • b i) := map_sum u _ _
    _ = ∑ i : Fin 4, colMatrix F i a * u (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]

private theorem expand_product
    (F : Fin 4 → Model 4) (u v : Model 4 →ₗ[ℝ] ℝ) (a : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    u (F a) * v (F a) = ∑ i : Fin 4, ∑ k : Fin 4,
      colMatrix F i a * colMatrix F k a * u (b i) * v (b k) := by
  intro b
  rw [expand_linear F u a, expand_linear F v a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

/- Move a frame index past the two covector indices. This same permutation
   later takes the second frame index inside the first contraction. -/
private theorem move_index (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ i, ∑ k, f a i k) = ∑ i, ∑ k, ∑ a, f a i k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem column_contraction
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (i k : Fin 4) (x y : ℝ) :
    (∑ a : Fin 4, colMatrix F i a * colMatrix F k a * x * y) =
      G⁻¹ i k * x * y := by
  rw [hinv, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  simp only [Matrix.transpose_apply]

private theorem linear_contraction
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (u v : Model 4 →ₗ[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ a : Fin 4, u (F a) * v (F a)) =
      ∑ i : Fin 4, ∑ k : Fin 4, G⁻¹ i k * u (b i) * v (b k) := by
  intro b
  calc
    _ = ∑ a : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
        colMatrix F i a * colMatrix F k a * u (b i) * v (b k) := by
      exact Finset.sum_congr rfl fun a _ => expand_product F u v a
    _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4,
        colMatrix F i a * colMatrix F k a * u (b i) * v (b k) :=
      move_index (fun a i k => colMatrix F i a * colMatrix F k a * u (b i) * v (b k))
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      exact column_contraction F G hinv i k (u (b i)) (v (b k))

/- Freeze the complementary input using the actual multilinear map.
   The order of the two entries in each update fixes which row of the
   metric is paired with which slot of U. -/
private theorem first_probe
    (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (y : Model 4) :
    ∃ u : Model 4 →ₗ[ℝ] ℝ, ∀ x, u x = T ![x,y] := by
  let C := T.toContinuousMultilinearMap.toMultilinearMap
  refine ⟨C.toLinearMap ![0,y] 0, ?_⟩
  intro x
  have h : Function.update (![0,y] : Fin 2 → Model 4) 0 x = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change T (Function.update (![0,y] : Fin 2 → Model 4) 0 x) = _
  rw [h]

private theorem second_probe
    (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (x : Model 4) :
    ∃ v : Model 4 →ₗ[ℝ] ℝ, ∀ y, v y = T ![x,y] := by
  let C := T.toContinuousMultilinearMap.toMultilinearMap
  refine ⟨C.toLinearMap ![x,0] 1, ?_⟩
  intro y
  have h : Function.update (![x,0] : Fin 2 → Model 4) 1 y = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change T (Function.update (![x,0] : Fin 2 → Model 4) 1 y) = _
  rw [h]

private theorem first_slot
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (y : Model 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ a : Fin 4, T ![F a,y] * U ![F a,y]) =
      ∑ i : Fin 4, ∑ k : Fin 4, G⁻¹ i k * T ![b i,y] * U ![b k,y] := by
  intro b
  obtain ⟨u, hu⟩ := first_probe T y
  obtain ⟨v, hv⟩ := first_probe U y
  simpa only [hu, hv] using linear_contraction F G hinv u v

private theorem second_slot
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (x z : Model 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ d : Fin 4, T ![x,F d] * U ![z,F d]) =
      ∑ j : Fin 4, ∑ l : Fin 4, G⁻¹ j l * T ![x,b j] * U ![z,b l] := by
  intro b
  obtain ⟨u, hu⟩ := second_probe T x
  obtain ⟨v, hv⟩ := second_probe U z
  simpa only [hu, hv] using linear_contraction F G hinv u v

/- After the first contraction i and k are independent, so the second
   pair of covectors is based at two different basis vectors. -/
private theorem weighted_second_slot
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (i k : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ d : Fin 4, G⁻¹ i k * T ![b i,F d] * U ![b k,F d]) =
      ∑ j : Fin 4, ∑ l : Fin 4,
        G⁻¹ i k * G⁻¹ j l * T ![b i,b j] * U ![b k,b l] := by
  intro b
  calc
    _ = G⁻¹ i k * ∑ d : Fin 4, T ![b i,F d] * U ![b k,F d] := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_assoc]
    _ = G⁻¹ i k * ∑ j : Fin 4, ∑ l : Fin 4,
          G⁻¹ j l * T ![b i,b j] * U ![b k,b l] :=
      congrArg (G⁻¹ i k * ·) (second_slot F G hinv T U (b i) (b k))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [mul_assoc]

private theorem sum_first_slot
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ a : Fin 4, ∑ d : Fin 4, T ![F a,F d] * U ![F a,F d]) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ d : Fin 4,
        G⁻¹ i k * T ![b i,F d] * U ![b k,F d] := by
  intro b
  calc
    _ = ∑ d : Fin 4, ∑ a : Fin 4, T ![F a,F d] * U ![F a,F d] :=
      Finset.sum_comm
    _ = ∑ d : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
          G⁻¹ i k * T ![b i,F d] * U ![b k,F d] := by
      apply Finset.sum_congr rfl
      intro d _
      exact first_slot F G hinv T U (F d)
    _ = _ := move_index (fun d i k => G⁻¹ i k * T ![b i,F d] * U ![b k,F d])

private theorem sum_both_slots
    (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ)
    (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ a : Fin 4, ∑ d : Fin 4, T ![F a,F d] * U ![F a,F d]) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        G⁻¹ i k * G⁻¹ j l * T ![b i,b j] * U ![b k,b l] := by
  intro b
  calc
    _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ d : Fin 4,
          G⁻¹ i k * T ![b i,F d] * U ![b k,F d] :=
      sum_first_slot F G hinv T U
    _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          G⁻¹ i k * G⁻¹ j l * T ![b i,b j] * U ![b k,b l] := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      exact weighted_second_slot F G hinv T U i k
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

/-- The actual six-coordinate pairing in an orthonormal metric frame is
    computed by contracting both covariant slots in the chart basis. -/
theorem six_actual_two_form_coordinates_contract_through_two_inverse_metric_entries :
  ∀ (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * G * D = 1 →
    ∀ (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let six := fun (α : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) =>
        (WithLp.toLp 2 (fun i : Fin 6 =>
          α ![F (ASDGeometry.pairFirst i),F (ASDGeometry.pairSecond i)]) :
            EuclideanSpace ℝ (Fin 6));
      ⟪six T, six U⟫_ℝ = (1 / 2 : ℝ) *
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          G⁻¹ i k * G⁻¹ j l * T ![b i,b j] * U ![b k,b l]) := by
  intro F G D hG T U b six
  have hinv : G⁻¹ = colMatrix F * (colMatrix F)ᵀ :=
    (inverse_identities D G hG).2.2
  exact (native_pairing F T U).trans
    (congrArg ((1 / 2 : ℝ) * ·) (sum_both_slots F G hinv T U))

private theorem checkedExpected :
  ∀ (F : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ),
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * G * D = 1 →
    ∀ (T U : Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let six := fun (α : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) =>
        (WithLp.toLp 2 (fun i : Fin 6 =>
          α ![F (ASDGeometry.pairFirst i),F (ASDGeometry.pairSecond i)]) :
            EuclideanSpace ℝ (Fin 6));
      ⟪six T, six U⟫_ℝ = (1 / 2 : ℝ) *
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          G⁻¹ i k * G⁻¹ j l * T ![b i,b j] * U ![b k,b l]) := six_actual_two_form_coordinates_contract_through_two_inverse_metric_entries

end KnotHolonomy.ProofExecution20261113.OriginalSixActualTwoFormCoordinatesContractThroughTwoInverseMetricEntries
