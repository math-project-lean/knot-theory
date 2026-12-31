import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCoulombSymbol
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombDifferentialProducts

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCoulombSymbol
open MeasureTheory Set
open scoped MeasureTheory ContDiff BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B359:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2569e86154df_B359_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B359" then
    IO.FS.withFile "B359_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"










private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Field := Fin 4 → E4 → ℝ

private def symbol (ξ : Fin 4 → ℝ) : Mat :=
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

private abbrev coordinateUnit (k : Fin 4) : Fin 4 → ℝ := Pi.single k 1

private def coefficient (k : Fin 4) : Mat := symbol (coordinateUnit k)

private theorem symbol_add (ξ η : Fin 4 → ℝ) :
    symbol (ξ + η) = symbol ξ + symbol η := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [symbol, Pi.add_apply, Matrix.add_apply, neg_add] <;> ring

private theorem symbol_normal (ξ : Fin 4 → ℝ) :
    (symbol ξ).transpose * symbol ξ = Matrix.diagonal (fun _ : Fin 4 => ∑ k : Fin 4, (ξ k) ^ 2) ∧
    symbol ξ * (symbol ξ).transpose = Matrix.diagonal (fun _ : Fin 4 => ∑ k : Fin 4, (ξ k) ^ 2) :=
  (flat_coulomb_symbol_normal_products ξ).2

private theorem unit_square_sum (k : Fin 4) : (∑ b : Fin 4, (coordinateUnit k b) ^ 2) = 1 := by
  classical
  rw [Finset.sum_eq_single k]
  · simp [coordinateUnit]
  · intro b _ hb
    simp [coordinateUnit, hb]
  · simp

private theorem units_square_sum (k l : Fin 4) (h : k ≠ l) :
    (∑ b : Fin 4, ((coordinateUnit k + coordinateUnit l) b) ^ 2) = 2 := by
  classical
  have hb (b : Fin 4) : ((coordinateUnit k + coordinateUnit l) b) ^ 2 =
      (coordinateUnit k b) ^ 2 + (coordinateUnit l b) ^ 2 := by
    by_cases hk : b = k
    · subst b
      simp [coordinateUnit, h]
    · by_cases hl : b = l
      · subst b
        simp [coordinateUnit, Ne.symm h]
      · simp [coordinateUnit, hk, hl]
  simp_rw [hb, Finset.sum_add_distrib, unit_square_sum]
  norm_num

private theorem coefficient_diagonal (k : Fin 4) :
    (coefficient k).transpose * coefficient k = 1 ∧
    coefficient k * (coefficient k).transpose = 1 := by
  simpa only [coefficient, unit_square_sum, Matrix.diagonal_one] using symbol_normal (coordinateUnit k)

private theorem remove_diagonal (P Q : Mat) (h : (1 + Q) + (P + 1) = 1 + 1) : P + Q = 0 := by
  calc
    _ = (1 + Q) + (P + 1) - (1 + 1) := by abel
    _ = _ := by rw [h, sub_self]

private theorem coefficient_mixed (k l : Fin 4) (h : k ≠ l) :
    (coefficient k).transpose * coefficient l + (coefficient l).transpose * coefficient k = 0 ∧
    coefficient k * (coefficient l).transpose + coefficient l * (coefficient k).transpose = 0 := by
  have hSymbol : symbol (coordinateUnit k + coordinateUnit l) = coefficient k + coefficient l :=
    symbol_add _ _
  have hTwo : (Matrix.diagonal (fun _ : Fin 4 => (2 : ℝ)) : Mat) = 1 + 1 := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> norm_num [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hNormal := symbol_normal (coordinateUnit k + coordinateUnit l)
  have hK := coefficient_diagonal k
  have hL := coefficient_diagonal l
  rw [hSymbol, units_square_sum k l h, hTwo] at hNormal
  refine ⟨remove_diagonal _ _ ?_, remove_diagonal _ _ ?_⟩
  · simpa only [Matrix.transpose_add, add_mul, mul_add, hK.1, hL.1] using hNormal.1
  · simpa only [Matrix.transpose_add, add_mul, mul_add, hK.2, hL.2] using hNormal.2

run_cmd recordBoundary "ACTUAL_B284_DIAGONAL_AND_MIXED_SYMBOL_PRODUCTS_END"

private abbrev D (w : E4 → ℝ) (k : Fin 4) (x : E4) : ℝ := fderiv ℝ w x (basis k)

private abbrev laplacian (w : Field) (i : Fin 4) (x : E4) : ℝ :=
  ∑ k : Fin 4, D (D (w i) k) k x

private def applyCoefficients (M : Fin 4 → Mat) (w : Field) (i : Fin 4) (x : E4) : ℝ :=
  ∑ k : Fin 4, ∑ j : Fin 4, M k i j * D (w j) k x

private theorem direction_smooth {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (k : Fin 4) :
    ContDiff ℝ ∞ (D w k) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  exact hD.clm_apply contDiff_const

private theorem direction_second_symmetric {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w)
    (k l : Fin 4) (x : E4) : D (D w k) l x = D (D w l) k x := by
  have hD : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hEval (a b : Fin 4) :
      D (D w a) b x = fderiv ℝ (fderiv ℝ w) x (basis b) (basis a) := by
    let E := ContinuousLinearMap.apply ℝ ℝ (basis a)
    have hChain := E.hasFDerivAt.comp x (hD x).hasFDerivAt
    exact congrArg (fun T : E4 →L[ℝ] ℝ => T (basis b)) hChain.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ w x := hw.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hEval k l, hEval l k]
  exact hSymm.eq (basis l) (basis k)

private theorem direction_sum {f : Field} (hf : ∀ j : Fin 4, ContDiff ℝ ∞ (f j))
    (k : Fin 4) (x : E4) :
    D (fun y : E4 => ∑ j : Fin 4, f j y) k x = ∑ j : Fin 4, D (f j) k x := by
  have h (j : Fin 4) (_ : j ∈ (Finset.univ : Finset (Fin 4))) : DifferentiableAt ℝ (f j) x :=
    (hf j).differentiable (by simp) x
  unfold D
  rw [fderiv_fun_sum h]
  let eval := ContinuousLinearMap.apply ℝ ℝ (basis k)
  change eval (∑ j : Fin 4, fderiv ℝ (f j) x) = ∑ j : Fin 4, eval (fderiv ℝ (f j) x)
  exact map_sum eval (fun j : Fin 4 => fderiv ℝ (f j) x) Finset.univ

private theorem direction_const_mul {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (k : Fin 4) (x : E4) :
    D (fun y : E4 => a * f y) k x = a * D f k x := by
  simp only [D, fderiv_const_mul (hf.differentiable (by simp) x), smul_apply, smul_eq_mul]

private theorem apply_coefficients_smooth (M : Fin 4 → Mat) {w : Field}
    (hw : ∀ j : Fin 4, ContDiff ℝ ∞ (w j)) (i : Fin 4) :
    ContDiff ℝ ∞ (applyCoefficients M w i) :=
  ContDiff.sum fun k _ => ContDiff.sum fun j _ =>
    contDiff_const.mul (direction_smooth (hw j) k)

private theorem apply_coefficients_compact (M : Fin 4 → Mat) {w : Field}
    (hw : ∀ j : Fin 4, HasCompactSupport (w j)) (i : Fin 4) :
    HasCompactSupport (applyCoefficients M w i) := by
  have h (k j : Fin 4) :
      HasCompactSupport (fun x : E4 => M k i j * D (w j) k x) :=
    (HasCompactSupport.fderiv_apply ℝ (hw j) (basis k)).mul_left (f := fun _ => M k i j)
  change HasCompactSupport (∑ k : Fin 4, ∑ j : Fin 4, fun x : E4 => M k i j * D (w j) k x)
  exact HasCompactSupport.finset_sum fun k _ => HasCompactSupport.finset_sum fun j _ => h k j

private theorem apply_coefficients_direction (M : Fin 4 → Mat) {w : Field}
    (hw : ∀ j : Fin 4, ContDiff ℝ ∞ (w j)) (a k : Fin 4) (x : E4) :
    D (applyCoefficients M w a) k x =
      ∑ l : Fin 4, ∑ j : Fin 4, M l a j * D (D (w j) l) k x := by
  have hInner (l j : Fin 4) :
      ContDiff ℝ ∞ (fun y : E4 => M l a j * D (w j) l y) :=
    contDiff_const.mul (direction_smooth (hw j) l)
  have hOuter (l : Fin 4) :
      ContDiff ℝ ∞ (fun y : E4 => ∑ j : Fin 4, M l a j * D (w j) l y) :=
    ContDiff.sum fun j _ => hInner l j
  unfold applyCoefficients
  rw [direction_sum hOuter]
  apply Finset.sum_congr rfl
  intro l _
  rw [direction_sum (hInner l)]
  apply Finset.sum_congr rfl
  intro j _
  exact direction_const_mul (direction_smooth (hw j) l) _ _ _

run_cmd recordBoundary "ACTUAL_SMOOTHNESS_SUPPORT_AND_DERIVATIVE_EXPANSION_END"

private theorem normal_product (M : Fin 4 → Mat)
    (hDiag : ∀ k : Fin 4, (M k).transpose * M k = 1)
    (hMixed : ∀ k l : Fin 4, k ≠ l → (M k).transpose * M l + (M l).transpose * M k = 0)
    {w : Field} (hw : ∀ j : Fin 4, ContDiff ℝ ∞ (w j)) (i : Fin 4) (x : E4) :
    applyCoefficients (fun k => (M k).transpose) (applyCoefficients M w) i x = laplacian w i x := by
  classical
  let K (k l : Fin 4) : Mat := (M k).transpose * M l
  let F (k l j : Fin 4) : ℝ := D (D (w j) l) k x
  let P : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4, K k l i j * F k l j
  let P' : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4, K l k i j * F k l j
  have hExpand : applyCoefficients (fun k => (M k).transpose) (applyCoefficients M w) i x = P := by
    change (∑ k : Fin 4, ∑ a : Fin 4, (M k).transpose i a * D (applyCoefficients M w a) k x) = _
    dsimp only [P, K, F]
    simp_rw [apply_coefficients_direction M hw, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
  have hSwap : P' = P := by
    dsimp only [P', P]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (K k l i j * ·) (direction_second_symmetric (hw j) k l x)
  have hLocal (k l : Fin 4) :
      (∑ j : Fin 4, (K k l i j + K l k i j) * F k l j) =
        if l = k then 2 * F k k i else 0 := by
    by_cases h : l = k
    · subst l
      rw [ite_eq_left rfl]
      have hId : K k k = 1 := hDiag k
      rw [hId, Finset.sum_eq_single i]
      · norm_num [Matrix.one_apply]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro j _
      have hMat : K k l + K l k = 0 := hMixed k l (Ne.symm h)
      have hEntry : K k l i j + K l k i j = 0 := congrFun (congrFun hMat i) j
      rw [hEntry, zero_mul]
  have hDouble : P + P = 2 * laplacian w i x := by
    calc
      _ = P + P' := congrArg (P + ·) hSwap.symm
      _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4,
          (K k l i j + K l k i j) * F k l j := by
        simp only [P, P', Finset.sum_add_distrib, add_mul]
      _ = _ := by
        simp_rw [hLocal, Finset.sum_ite_eq']
        simp [laplacian, F, Finset.mul_sum]
  rw [hExpand]
  linarith only [hDouble]

run_cmd recordBoundary "ACTUAL_SYMMETRIC_HESSIAN_CONTRACTION_END"


theorem original_flat_coulomb_differential_normal_products :
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let Δ := fun (w : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
    ∑ k : Fin 4, D (D (w i) k) k x;
  let L := fun (w : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
    ∑ k : Fin 4, ∑ i : Fin 4, A k a i * D (w i) k x;
  let R := fun (w : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
    ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (w a) k x;
  ∀ w : Fin 4 → E4 → ℝ, (∀ i : Fin 4, ContDiff ℝ ∞ (w i)) →
    (∀ i : Fin 4, ContDiff ℝ ∞ (L w i) ∧ ContDiff ℝ ∞ (R w i)) ∧
    (∀ i : Fin 4, ∀ x : E4, R (L w) i x = Δ w i x ∧ L (R w) i x = Δ w i x) ∧
    ((∀ i : Fin 4, HasCompactSupport (w i)) →
      ∀ i : Fin 4, HasCompactSupport (L w i) ∧ HasCompactSupport (R w i)) := by
  dsimp only
  intro w hw
  change (∀ i : Fin 4, ContDiff ℝ ∞ (applyCoefficients coefficient w i) ∧
      ContDiff ℝ ∞ (applyCoefficients (fun k => (coefficient k).transpose) w i)) ∧
    (∀ i : Fin 4, ∀ x : E4,
      applyCoefficients (fun k => (coefficient k).transpose) (applyCoefficients coefficient w) i x =
        laplacian w i x ∧
      applyCoefficients coefficient (applyCoefficients (fun k => (coefficient k).transpose) w) i x =
        laplacian w i x) ∧
    ((∀ i : Fin 4, HasCompactSupport (w i)) →
      ∀ i : Fin 4, HasCompactSupport (applyCoefficients coefficient w i) ∧
        HasCompactSupport (applyCoefficients (fun k => (coefficient k).transpose) w i))
  refine ⟨fun i => ⟨apply_coefficients_smooth _ hw i, apply_coefficients_smooth _ hw i⟩, ?_, ?_⟩
  · intro i x
    refine ⟨normal_product coefficient (fun k => (coefficient_diagonal k).1)
      (fun k l h => (coefficient_mixed k l h).1) hw i x, ?_⟩
    have hDiag (k : Fin 4) : (coefficient k).transpose.transpose * (coefficient k).transpose = 1 := by
      simpa only [Matrix.transpose_transpose] using (coefficient_diagonal k).2
    have hMixed (k l : Fin 4) (h : k ≠ l) :
        (coefficient k).transpose.transpose * (coefficient l).transpose +
          (coefficient l).transpose.transpose * (coefficient k).transpose = 0 := by
      simpa only [Matrix.transpose_transpose] using (coefficient_mixed k l h).2
    simpa only [Matrix.transpose_transpose] using
      normal_product (fun k => (coefficient k).transpose) hDiag hMixed hw i x
  · intro hC i
    exact ⟨apply_coefficients_compact _ hC i, apply_coefficients_compact _ hC i⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_COULOMB_RL_AND_LR_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombDifferentialProducts
