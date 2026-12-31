import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

universe u

open scoped Matrix

/- The derivative of the actual volume coefficient uses the ordinary
   determinant on the four coordinate columns. -/
section MetricDerivative

variable {n : ℕ}

private def determinantMap :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ where
  toMultilinearMap := (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap
  cont := by
    change Continuous (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det)
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop

private theorem determinant_derivative
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {A' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun z => A z i j) (A' i j) t) :
    HasDerivAt (fun z => (A z).det)
      (∑ i, ((A t).updateRow i (A' i)).det) t := by
  let G : ℝ → (Fin n → Fin n → ℝ) := fun z i j => A z i j
  have hG : HasDerivAt G (fun i j => A' i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hD := ((determinantMap (n := n)).hasFDerivAt (G t)).comp_hasDerivAt t hG
  simp only [ContinuousMultilinearMap.linearDeriv_apply] at hD
  have hFn : ((determinantMap (n := n)) ∘ G) = (fun z => (A z).det) := by
    funext z
    rfl
  rw [hFn] at hD
  exact hD

private theorem determinant_row_left
    (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (A.updateRow i ((B * A) i)).det = B i i * A.det := by
  have h : (B * A) i = ∑ j, B i j • A j := by
    funext l
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Matrix.det_updateRow_sum, smul_eq_mul]

private theorem determinant_update_add (A B C : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, (A.updateRow i ((B + C) i)).det) =
      (∑ i, (A.updateRow i (B i)).det) + ∑ i, (A.updateRow i (C i)).det := by
  have hRow (i : Fin n) : (B + C) i = B i + C i := by
    funext j
    rfl
  simp_rw [hRow, Matrix.det_updateRow_add, Finset.sum_add_distrib]

private theorem determinant_derivative_right
    (M B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, (M.updateRow i ((M * B) i)).det) = (∑ i, B i i) * M.det := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => M + t • (M * B)
  have hA (i j : Fin n) : HasDerivAt (fun t => A t i j) ((M * B) i j) 0 := by
    simpa only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const ((M * B) i j)).const_add (M i j)
  have hAt (i j : Fin n) : HasDerivAt (fun t => (A t)ᵀ i j) ((Bᵀ * Mᵀ) i j) 0 := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
    exact hA j i
  have h1 := determinant_derivative hA
  have h2 := determinant_derivative hAt
  simp only [Matrix.det_transpose] at h2
  have h := h1.unique h2
  have hAt0 : A 0 = M := by simp [A]
  rw [hAt0] at h
  simpa only [determinant_row_left, Matrix.transpose_apply, Matrix.det_transpose, Finset.sum_mul] using h

private theorem metric_det_derivative
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, HasDerivAt (fun z => A z i j) ((Bᵀ * A t + A t * B) i j) t) :
    HasDerivAt (fun z => (A z).det) (2 * (∑ i, B i i) * (A t).det) t := by
  have hD := determinant_derivative h
  rw [determinant_update_add, determinant_derivative_right] at hD
  simp only [determinant_row_left, Matrix.transpose_apply, ← Finset.sum_mul] at hD
  convert hD using 1
  ring

private theorem metric_volume_derivative
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t s : ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hpos : 0 < (A t).det)
    (h : ∀ i j, HasDerivAt (fun z => A z i j) ((Bᵀ * A t + A t * B) i j) t) :
    HasDerivAt (fun z => s * Real.sqrt (A z).det)
      ((∑ i, B i i) * (s * Real.sqrt (A t).det)) t := by
  have hd := ((metric_det_derivative B h).sqrt hpos.ne').const_mul s
  have hs := Real.sqrt_pos.2 hpos
  have hDenom : 2 * Real.sqrt (A t).det ≠ 0 := mul_ne_zero (by norm_num) hs.ne'
  have hDiv : ((2 * (∑ i, B i i)) * (A t).det) / (2 * Real.sqrt (A t).det) =
      (∑ i, B i i) * Real.sqrt (A t).det := by
    apply (div_eq_iff hDenom).2
    calc
      _ = (2 * (∑ i, B i i)) * Real.sqrt (A t).det ^ 2 := by rw [Real.sq_sqrt hpos.le]
      _ = _ := by ring
  rw [hDiv] at hd
  convert hd using 1
  ring

private theorem matrix_mul_derivative
    {A R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' R' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (A' i j) t)
    (hR : ∀ i j, HasDerivAt (fun z => R z i j) (R' i j) t)
    (i j : Fin n) :
    HasDerivAt (fun z => (A z * R z) i j) ((A' * R t + A t * R') i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply, add_comm] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hA i l).mul (hR l j))

private theorem compatible_inverse_derivative
    {A R : ℝ → Matrix (Fin n) (Fin n) ℝ} {R' : Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) ((Bᵀ * A t + A t * B) i j) t)
    (hR : ∀ i j, HasDerivAt (fun z => R z i j) (R' i j) t)
    (hAR : ∀ᶠ z in 𝓝 t, A z * R z = 1)
    (hRA : R t * A t = 1) :
    R' = -(B * R t + R t * Bᵀ) := by
  have hARt : A t * R t = 1 := hAR.self_of_nhds
  have hD : (Bᵀ * A t + A t * B) * R t + A t * R' = 0 := by
    ext i j
    have hmul := matrix_mul_derivative hA hR i j
    have hConst : HasDerivAt (fun z : ℝ => (A z * R z) i j) 0 t := by
      apply (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq
      exact hAR.mono fun z hz => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hz
    exact hmul.unique hConst
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => R t * M) hD
  simp only [mul_add, add_mul, ← Matrix.mul_assoc, hRA, one_mul, mul_zero] at h
  have hh : R t * Bᵀ * A t * R t = R t * Bᵀ := by
    rw [mul_assoc (R t * Bᵀ), hARt, mul_one]
  rw [hh] at h
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (R t * Bᵀ + B * R t) + R' := by abel
    _ = 0 := h

end MetricDerivative

section HodgeKernel

private abbrev FourArray := Matrix (Fin 4) (Fin 4) ℝ
private abbrev FourVector := Fin 4 → ℝ

private def fourRows (x y z w : FourVector) : FourArray :=
  Matrix.of ![x, y, z, w]

private def fourDet (x y z w : FourVector) : ℝ :=
  (fourRows x y z w).det

private def matrixColumn (R : FourArray) (j : Fin 4) : FourVector := fun i => R i j

private theorem update_four_row_zero (x y z w v : FourVector) :
    (fourRows x y z w).updateRow 0 v = fourRows v y z w := by
  ext i j
  fin_cases i <;> simp [fourRows, Matrix.updateRow_apply]

private theorem update_four_row_one (x y z w v : FourVector) :
    (fourRows x y z w).updateRow 1 v = fourRows x v z w := by
  ext i j
  fin_cases i <;> simp [fourRows, Matrix.updateRow_apply]

private theorem update_four_row_two (x y z w v : FourVector) :
    (fourRows x y z w).updateRow 2 v = fourRows x y v w := by
  ext i j
  fin_cases i <;> simp [fourRows, Matrix.updateRow_apply]

private theorem update_four_row_three (x y z w v : FourVector) :
    (fourRows x y z w).updateRow 3 v = fourRows x y z v := by
  ext i j
  fin_cases i <;> simp [fourRows, Matrix.updateRow_apply]

private theorem determinant_variation_four (x y z w x' y' z' w' : FourVector) :
    (∑ i, ((fourRows x y z w).updateRow i (fourRows x' y' z' w' i)).det) =
      fourDet x' y z w + (fourDet x y' z w + (fourDet x y z' w + fourDet x y z w')) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((fourRows x y z w).updateRow 0 x').det +
    (((fourRows x y z w).updateRow 1 y').det +
      (((fourRows x y z w).updateRow 2 z').det + ((fourRows x y z w).updateRow 3 w').det)) = _
  rw [update_four_row_zero, update_four_row_one, update_four_row_two, update_four_row_three]
  rfl

private theorem determinant_table_trace (B : FourArray) (x y z w : FourVector) :
    fourDet (B *ᵥ x) y z w + (fourDet x (B *ᵥ y) z w +
      (fourDet x y (B *ᵥ z) w + fourDet x y z (B *ᵥ w))) =
    (∑ i, B i i) * fourDet x y z w := by
  have hM : fourRows x y z w * Bᵀ =
      fourRows (B *ᵥ x) (B *ᵥ y) (B *ᵥ z) (B *ᵥ w) := by
    ext i j
    fin_cases i <;>
      simp [fourRows, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have h := determinant_derivative_right (fourRows x y z w) Bᵀ
  rw [hM, determinant_variation_four] at h
  simpa only [Matrix.transpose_apply, fourDet] using h

private theorem determinant_third_variation (x y z w : FourVector)
    (f : Fin 4 → FourVector) (c : Fin 4 → ℝ) :
    fourDet x y (-z - ∑ i, c i • f i) w =
      -fourDet x y z w - ∑ i, c i * fourDet x y (f i) w := by
  let L := determinantMap.toContinuousLinearMap (fourRows x y z w) 2
  have hL (v : FourVector) : L v = fourDet x y v w := by
    change ((fourRows x y z w).updateRow 2 v).det = _
    rw [update_four_row_two]
    rfl
  simp only [← hL, map_sub, map_neg, map_sum, map_smul, smul_eq_mul]

private theorem determinant_fourth_variation (x y z w : FourVector)
    (f : Fin 4 → FourVector) (c : Fin 4 → ℝ) :
    fourDet x y z (-w - ∑ i, c i • f i) =
      -fourDet x y z w - ∑ i, c i * fourDet x y z (f i) := by
  let L := determinantMap.toContinuousLinearMap (fourRows x y z w) 3
  have hL (v : FourVector) : L v = fourDet x y z v := by
    change ((fourRows x y z w).updateRow 3 v).det = _
    rw [update_four_row_three]
    rfl
  simp only [← hL, map_sub, map_neg, map_sum, map_smul, smul_eq_mul]

private theorem determinant_first_two_row_zero (x y z w : FourVector) :
    fourDet 0 y z w = 0 ∧ fourDet x 0 z w = 0 := by
  constructor
  · exact Matrix.det_eq_zero_of_row_eq_zero 0 (fun _ => rfl)
  · exact Matrix.det_eq_zero_of_row_eq_zero 1 (fun _ => rfl)

private theorem inverse_column_rate (R B : FourArray) (j : Fin 4) :
    matrixColumn (-(B * R + R * Bᵀ)) j =
      -(B *ᵥ matrixColumn R j) - ∑ l, B j l • matrixColumn R l := by
  funext i
  simp only [matrixColumn, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.neg_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun l _ => mul_comm (R i l) (B j l)

private def hodgeKernel (ρ : ℝ) (R : FourArray) (x y : FourVector) (a b : Fin 4) : ℝ :=
  ρ * fourDet x y (matrixColumn R a) (matrixColumn R b)

private theorem hodge_kernel_derivative
    {ρ : ℝ → ℝ} {R : ℝ → FourArray} {t : ℝ} (B : FourArray)
    (hρ : HasDerivAt ρ ((∑ i, B i i) * ρ t) t)
    (hR : ∀ i j, HasDerivAt (fun z => R z i j) ((-(B * R t + R t * Bᵀ)) i j) t)
    (x y : FourVector) (a b : Fin 4) :
    HasDerivAt (fun u => hodgeKernel (ρ u) (R u) x y a b)
      (hodgeKernel (ρ t) (R t) (B *ᵥ x) y a b +
        hodgeKernel (ρ t) (R t) x (B *ᵥ y) a b -
        ((∑ l, B a l * hodgeKernel (ρ t) (R t) x y l b) +
          ∑ l, B b l * hodgeKernel (ρ t) (R t) x y a l)) t := by
  let R' := -(B * R t + R t * Bᵀ)
  let M (u : ℝ) := fourRows x y (matrixColumn (R u) a) (matrixColumn (R u) b)
  let V := fourRows 0 0 (matrixColumn R' a) (matrixColumn R' b)
  have hM (i j : Fin 4) : HasDerivAt (fun u => M u i j) (V i j) t := by
    fin_cases i
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
    · exact hR j a
    · exact hR j b
  have hDet := determinant_derivative hM
  have hDet' : HasDerivAt (fun u => (M u).det)
      (fourDet x y (matrixColumn R' a) (matrixColumn (R t) b) +
        fourDet x y (matrixColumn (R t) a) (matrixColumn R' b)) t := by
    dsimp only [M, V] at hDet
    rw [determinant_variation_four, (determinant_first_two_row_zero x y _ _).1,
      (determinant_first_two_row_zero x y _ _).2, zero_add, zero_add] at hDet
    exact hDet
  have h := hρ.mul hDet'
  convert h using 1
  · rfl
  · dsimp only [R', M, hodgeKernel]
    rw [inverse_column_rate, inverse_column_rate, determinant_third_variation,
      determinant_fourth_variation]
    have hBase : (fourRows x y (matrixColumn (R t) a) (matrixColumn (R t) b)).det =
        fourDet x y (matrixColumn (R t) a) (matrixColumn (R t) b) := rfl
    rw [hBase]
    have hPull (c : Fin 4 → ℝ) (f : Fin 4 → ℝ) :
        (∑ l, c l * (ρ t * f l)) = ρ t * ∑ l, c l * f l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hPull, hPull]
    have hTrace := determinant_table_trace B x y (matrixColumn (R t) a) (matrixColumn (R t) b)
    linear_combination (ρ t) * hTrace

end HodgeKernel


section CovariantHodgeAlgebra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def kernelAct (K : Fin 4 → Fin 4 → ℝ) (U : Fin 4 → Fin 4 → F) : F :=
  ∑ a : Fin 4, ∑ b : Fin 4, K a b • U a b

private def tailConnection (B : FourArray) (U : Fin 4 → Fin 4 → F)
    (a b : Fin 4) : F :=
  (∑ l, B l a • U l b) + ∑ l, B l b • U a l

private theorem kernelAct_map {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : F →L[ℝ] Q) (K : Fin 4 → Fin 4 → ℝ) (U : Fin 4 → Fin 4 → F) :
    L (kernelAct K U) = kernelAct K (fun a b => L (U a b)) := by
  simp only [kernelAct, map_sum, map_smul]

private theorem kernel_right_conn_first (B : FourArray)
    (K : Fin 4 → Fin 4 → ℝ) (U : Fin 4 → Fin 4 → F) :
    (∑ a, ∑ b, (∑ l, B a l * K l b) • U a b) =
      ∑ a, ∑ b, K a b • ∑ l, B l a • U l b := by
  simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
  calc
    _ = ∑ b, ∑ a, ∑ l, B a l • (K l b • U a b) := Finset.sum_comm
    _ = ∑ b, ∑ l, ∑ a, B a l • (K l b • U a b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ b, ∑ a, B a l • (K l b • U a b) := Finset.sum_comm
    _ = _ := by simp only [smul_comm (B _ _) (K _ _)]

private theorem kernel_right_conn_second (B : FourArray)
    (K : Fin 4 → Fin 4 → ℝ) (U : Fin 4 → Fin 4 → F) :
    (∑ a, ∑ b, (∑ l, B b l * K a l) • U a b) =
      ∑ a, ∑ b, K a b • ∑ l, B l b • U a l := by
  simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [smul_comm (B _ _) (K _ _)]

private theorem chart_hodge_commutation_algebra
    {ρ : ℝ → ℝ} {R : ℝ → FourArray} {T : ℝ → Fin 4 → Fin 4 → F}
    {T' : Fin 4 → Fin 4 → F} {t : ℝ} (B : FourArray)
    (hρ : HasDerivAt ρ ((∑ i, B i i) * ρ t) t)
    (hR : ∀ i j, HasDerivAt (fun z => R z i j) ((-(B * R t + R t * Bᵀ)) i j) t)
    (hT : ∀ a b, HasDerivAt (fun z => T z a b) (T' a b) t)
    (x y : FourVector) :
    HasDerivAt (fun u => kernelAct (hodgeKernel (ρ u) (R u) x y) (T u))
      (kernelAct (hodgeKernel (ρ t) (R t) (B *ᵥ x) y) (T t) +
        kernelAct (hodgeKernel (ρ t) (R t) x (B *ᵥ y)) (T t) +
        kernelAct (hodgeKernel (ρ t) (R t) x y)
          (fun a b => T' a b - tailConnection B (T t) a b)) t := by
  let K := hodgeKernel (ρ t) (R t) x y
  let Kx := hodgeKernel (ρ t) (R t) (B *ᵥ x) y
  let Ky := hodgeKernel (ρ t) (R t) x (B *ᵥ y)
  let r₁ (a b : Fin 4) := ∑ l, B a l * K l b
  let r₂ (a b : Fin 4) := ∑ l, B b l * K a l
  have hd (a b : Fin 4) :
      HasDerivAt (fun z => hodgeKernel (ρ z) (R z) x y a b • T z a b)
        (K a b • T' a b + (Kx a b + Ky a b - (r₁ a b + r₂ a b)) • T t a b) t := by
    change HasDerivAt ((fun u => hodgeKernel (ρ u) (R u) x y a b) • fun z => T z a b) _ t
    exact (hodge_kernel_derivative B hρ hR x y a b).smul (hT a b)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hd a b))
  change HasDerivAt (fun u => kernelAct (hodgeKernel (ρ u) (R u) x y) (T u)) _ t at h
  apply h.congr_deriv
  change _ = kernelAct Kx (T t) + kernelAct Ky (T t) +
    kernelAct K (fun a b => T' a b - tailConnection B (T t) a b)
  have h₁ := kernel_right_conn_first B K (T t)
  have h₂ := kernel_right_conn_second B K (T t)
  simp only [kernelAct, tailConnection, sub_smul, add_smul, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change _ = _
  rw [show (∑ a, ∑ b, r₁ a b • T t a b) = _ from h₁,
    show (∑ a, ∑ b, r₂ a b • T t a b) = _ from h₂]
  abel

end CovariantHodgeAlgebra

section NativeChartHodge

open private chartMetric_inverse_entry_smooth from
  KnotHolonomy.ProofExecution20261113.ChartLeviCivita

set_option linter.style.haveILetI false in
private theorem original_chart_hodge_line_rule
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (g : ASDGeometry.Metric G)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) a).target →
    ∀ (i : Fin 4) (sgn : ℝ) (T : Model 4 → Fin 4 → Fin 4 → F),
      (∀ j k, DifferentiableAt ℝ (fun w => T w j k) z) →
    let e := EuclideanSpace.basisFun (Fin 4) ℝ i
    let A := CovariantSobolev.chartMetric g a
    let B : FourArray := fun j k => CovariantSobolev.christoffel g a z j i k
    let S := fun w => sgn * Real.sqrt (A w).det
    let δT := fun j k => fderiv ℝ (fun w => T w j k) z e
    ∀ x y : FourVector,
      HasDerivAt (fun t : ℝ =>
        kernelAct (hodgeKernel (S (z + t • e)) (A (z + t • e))⁻¹ x y)
          (T (z + t • e)))
        (kernelAct (hodgeKernel (S z) (A z)⁻¹ (B *ᵥ x) y) (T z) +
          kernelAct (hodgeKernel (S z) (A z)⁻¹ x (B *ᵥ y)) (T z) +
          kernelAct (hodgeKernel (S z) (A z)⁻¹ x y)
            (fun j k => δT j k - tailConnection B (T z) j k)) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a z hz i sgn T hT e A B S δT x y
  let path := fun t : ℝ => z + t • e
  let Gram := fun t => A (path t)
  let Inv := fun t => (Gram t)⁻¹
  let V := (extChartAt (𝓡 4) a).target
  have hV : IsOpen V := isOpen_extChartAt_target a
  have h0 : path 0 = z := by simp [path]
  have hPath : HasDerivAt path e 0 := by
    simpa only [path, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hLoc : ∀ᶠ t in 𝓝 (0 : ℝ), path t ∈ V :=
    hPath.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa only [h0] using hz))
  have hDerivative (f : Model 4 → F) (hf : DifferentiableAt ℝ f z) :
      HasDerivAt (fun t : ℝ => f (path t)) (fderiv ℝ f z e) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f z) (path 0) := by
      rw [h0]
      exact hf.hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hPath
  have hDerivativeR (f : Model 4 → ℝ) (hf : DifferentiableAt ℝ f z) :
      HasDerivAt (fun t : ℝ => f (path t)) (fderiv ℝ f z e) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f z) (path 0) := by
      rw [h0]
      exact hf.hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hPath
  have hGram (j k : Fin 4) : HasDerivAt (fun t => Gram t j k)
      ((Bᵀ * Gram 0 + Gram 0 * B) j k) 0 := by
    have hd := hDerivativeR (fun w => A w j k)
      (((g.coefficients_smooth a j k z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
    apply hd.congr_deriv
    have hc := ChartLeviCivita.christoffel_metric_compatible g a z hz i j k
    change (fderiv ℝ (fun w => A w j k) z) e = _
    rw [hc]
    simp only [Gram, h0, A, B, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hDet : 0 < (Gram 0).det := by
    change 0 < (A (path 0)).det
    rw [h0]
    exact (ChartLeviCivita.chartMetric_posDef g a z hz).det_pos
  have hMass := metric_volume_derivative (s := sgn) B hDet hGram
  let R' : FourArray := fun j k => fderiv ℝ (fun w => (A w)⁻¹ j k) z e
  have hInvPath (j k : Fin 4) : HasDerivAt (fun t => Inv t j k) (R' j k) 0 :=
    hDerivativeR (fun w => (A w)⁻¹ j k)
      (((chartMetric_inverse_entry_smooth g a j k z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
  have hRight : ∀ᶠ t in 𝓝 (0 : ℝ), Gram t * Inv t = 1 :=
    hLoc.mono fun t ht => ChartLeviCivita.chartMetric_mul_inverse g a (path t) ht
  have hLeft : Inv 0 * Gram 0 = 1 :=
    ChartLeviCivita.chartMetric_inverse_mul g a (path 0) (by simpa only [h0] using hz)
  have hR := compatible_inverse_derivative B hGram hInvPath hRight hLeft
  rw [hR] at hInvPath
  have hData (j k : Fin 4) : HasDerivAt (fun t => T (path t) j k) (δT j k) 0 :=
    hDerivative (fun w => T w j k) (hT j k)
  have hFinal := chart_hodge_commutation_algebra B hMass hInvPath hData x y
  simpa only [S, Gram, Inv, h0] using hFinal

end NativeChartHodge

section ActualHodgeRead

open Module
open scoped MatrixOrder Matrix.Norms.Elementwise
open private axis coordinate_sum coordinateHodge inverse_sqrt_gram unitVec
  mulVec_unitVec bilinear_slots wedge_value wedgeCoeff raisedRow alternating_swap
  coordinateHodge_change determinant_contracts_two_indices rowsDet
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private abbrev V4 := Model 4
private abbrev M4 := FourArray
private abbrev R4 := FourVector

set_option linter.style.haveILetI false in
set_option maxHeartbeats 12000000 in
private theorem native_hodge_rows_in_physical_axes
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : V4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F),
      let v := fun i : Fin 4 => e (axis i)
      let M : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
      let A : M4 := fun i j => g.tensor q (v i) (v j)
      Matrix.PosDef A →
      ∀ sgn : ℝ, ASDGeometry.volumeCoefficient G g q * M.det = sgn * Real.sqrt A.det →
      ∀ i j : Fin 4,
        ASDGeometry.hodgeAt G g q T ![v i,v j] =
          (sgn * Real.sqrt A.det) • coordinateHodge A⁻¹ (fun k l => T ![v k,v l])
            (unitVec i) (unitVec j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ e T v M A hApos sgn hOrientation
  classical
  let f := ASDGeometry.tangentFrame G q
  let c := ASDGeometry.tangentCoordinates G q
  let G₀ := ASDGeometry.metricGram G g q
  let readN := fun i j : Fin 4 => T ![f i,f j]
  let readA := fun i j : Fin 4 => T ![v i,v j]
  let eval := fun (w : R4) => c.symm (WithLp.toLp 2 w)
  have hExpand (w : R4) : eval w = ∑ i, w i • f i := by
    symm
    simpa only [f, ASDGeometry.tangentFrame, map_sum, map_smul,
      EuclideanSpace.basisFun_apply,axis,eval,c] using
      congrArg c.symm (coordinate_sum (WithLp.toLp 2 w : V4))
  have hMat (w : R4) : M *ᵥ w = (c (e (WithLp.toLp 2 w))).ofLp := by
    funext i
    let p : V4 →L[ℝ] ℝ := PiLp.proj 2 _ i
    let D := p.comp (c.toContinuousLinearMap.comp e.toContinuousLinearMap)
    change (∑ j, M i j * w j) = D (WithLp.toLp 2 w)
    rw [← coordinate_sum (WithLp.toLp 2 w : V4), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change M i j * w j = w j * M i j
    exact mul_comm _ _
  have hMe (w : R4) : eval (M *ᵥ w) = ∑ i, w i • v i := by
    rw [hMat]
    change c.symm (WithLp.toLp 2 ((c (e (WithLp.toLp 2 w))).ofLp)) = _
    rw [WithLp.toLp_ofLp, c.symm_apply_apply]
    simpa only [v, map_sum, map_smul] using
      (congrArg e (coordinate_sum (WithLp.toLp 2 w : V4))).symm
  have hUnit (i : Fin 4) : eval (M *ᵥ unitVec i) = v i := by
    rw [hMe]
    simp [unitVec, ite_smul]
  have hMunit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro a b h
    rw [hMat, hMat] at h
    have h' : c (e (WithLp.toLp 2 a)) = c (e (WithLp.toLp 2 b)) := WithLp.ofLp_injective 2 h
    exact WithLp.toLp_injective 2 (e.injective (c.injective h')))
  have hMtInv : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hMunit
  have hGram : A = Mᵀ * (G₀ * M) := by
    ext i j
    change g.tensor q (v i) (v j) = (Mᵀ * (G₀ * M)) i j
    rw [← hUnit i, ← hUnit j, hExpand, hExpand, mulVec_unitVec, mulVec_unitVec]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    change M m j * (M k i * G₀ k m) = M k i * (G₀ k m * M m j)
    ring
  have hInv : G₀⁻¹ = M * (A⁻¹ * Mᵀ) := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = (Mᵀ)⁻¹ * (A * (A⁻¹ * Mᵀ)) := by
        nth_rw 2 [hGram]
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMtInv, Matrix.one_mul]
      _ = 1 := by
        rw [← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hApos.isUnit),
          Matrix.one_mul, Matrix.nonsing_inv_mul _ hMtInv]
  let S := CFC.sqrt A
  let Q := S⁻¹
  let R := M * Q
  obtain ⟨hQ, _⟩ := inverse_sqrt_gram A hApos
  have hR : G₀⁻¹ = R * Rᵀ := by
    change A⁻¹ = Q * Qᵀ at hQ
    rw [hInv, hQ]
    simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    ((CFC.isUnit_sqrt_iff A hApos.posSemidef.nonneg).mpr hApos.isUnit)
  have hQu (i : Fin 4) : Q *ᵥ (S *ᵥ unitVec i) = unitVec i := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
  have hRu (i : Fin 4) : R *ᵥ (S *ᵥ unitVec i) = M *ᵥ unitVec i := by
    change (M * Q) *ᵥ (S *ᵥ unitVec i) = M *ᵥ unitVec i
    rw [← Matrix.mulVec_mulVec, hQu]
  have hRaised (i j : Fin 4) : raisedRow Rᵀ readN i j = raisedRow Qᵀ readA i j := by
    have hCol (k : Fin 4) : (fun m => R m k) = M *ᵥ (fun m => Q m k) := rfl
    calc
      _ = T ![eval (fun m => R m i), eval (fun m => R m j)] := by
        simp only [hExpand]
        exact (bilinear_slots T.toContinuousMultilinearMap f (fun m => R m i) (fun m => R m j)).symm
      _ = _ := by
        simp only [hCol, hMe]
        exact bilinear_slots T.toContinuousMultilinearMap v (fun m => Q m i) (fun m => Q m j)
  have hCov (w : R4) (i : Fin 4) : ASDGeometry.tangentCovector G q i (eval w) = w i := by
    change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) (c (c.symm (WithLp.toLp 2 w))) = _
    rw [c.apply_symm_apply]
    rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  have hRaw (a b : R4) :
      ASDGeometry.hodgeAt G g q T ![eval a,eval b] =
        ASDGeometry.volumeCoefficient G g q • coordinateHodge G₀⁻¹ readN a b := by
    unfold ASDGeometry.hodgeAt coordinateHodge
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      ASDGeometry.twoFormBasis, wedge_value, hCov]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (b (ASDGeometry.pairFirst k)) (a (ASDGeometry.pairSecond k))]
    exact smul_comm (wedgeCoeff a b k) (ASDGeometry.volumeCoefficient G g q)
      (raisedRow G₀⁻¹ readN (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))
  have hChange (i j : Fin 4) :
      ASDGeometry.hodgeAt G g q T ![v i,v j] =
        (sgn * Real.sqrt A.det) • coordinateHodge A⁻¹ readA (unitVec i) (unitVec j) := by
    let a := S *ᵥ unitVec i
    let b := S *ᵥ unitVec j
    have hRi : R *ᵥ a = M *ᵥ unitVec i := hRu i
    have hRj : R *ᵥ b = M *ᵥ unitVec j := hRu j
    have hQi : Q *ᵥ a = unitVec i := hQu i
    have hQj : Q *ᵥ b = unitVec j := hQu j
    have hQ' : A⁻¹ = Q * Qᵀ := hQ
    have hVol : ASDGeometry.volumeCoefficient G g q * R.det = (sgn * Real.sqrt A.det) * Q.det := by
      change ASDGeometry.volumeCoefficient G g q * (M * Q).det = (sgn * Real.sqrt A.det) * Q.det
      rw [Matrix.det_mul, ← mul_assoc, hOrientation]
    rw [← hUnit i, ← hUnit j, ← hRi, ← hRj, hRaw, hR, hQ', ← hQi, ← hQj]
    rw [coordinateHodge_change R readN (fun k m => alternating_swap T (f k) (f m)),
      coordinateHodge_change Q readA (fun k m => alternating_swap T (v k) (v m))]
    rw [smul_smul, smul_smul, hVol]
    simp only [coordinateHodge, hRaised]
  exact hChange

private theorem half_kernel_matches_signed_hodge
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : FourArray) (ρ : ℝ) (T : Fin 4 → Fin 4 → F)
    (hT : ∀ a b, T b a = -T a b) (x y : FourVector) :
    (1 / 2 : ℝ) • kernelAct (hodgeKernel ρ R x y) T =
      ρ • coordinateHodge R T x y := by
  have h : kernelAct (hodgeKernel ρ R x y) T = ρ • ((2 : ℝ) • coordinateHodge R T x y) := by
    simp only [kernelAct, hodgeKernel, mul_smul, ← Finset.smul_sum]
    congr 1
    change (∑ a : Fin 4, ∑ b : Fin 4,
      rowsDet x y (fun i => R i a) (fun i => R i b) • T a b) = _
    exact determinant_contracts_two_indices R T hT x y
  rw [h, smul_comm (1/2 : ℝ) ρ, smul_smul (1/2 : ℝ) (2 : ℝ)]
  norm_num

end ActualHodgeRead

section ExactChartHodge

open private axis unitVec coordinateHodge native_ambient_inclusion_orientation_ne_zero
  physical_volume_coefficient_in_actual_axes alternating_swap
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem original_hodge_reads_its_same_chart_kernel
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (g : ASDGeometry.Metric G)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      let c := extChartAt (𝓡 4) a
      z ∈ c.target →
    ∀ T : TangentSpace (𝓡 4) (c.symm z) [⋀^Fin 2]→L[ℝ] F,
      let A := CovariantSobolev.chartMetric g a z
      let v := chartFrame a z
      let U := fun i j => T ![v i, v j]
      let s : ℝ := if 0 < ASDGeometry.orientationForm G (c.symm z) v then 1 else -1
      ∀ i j : Fin 4,
        ASDGeometry.hodgeAt G g (c.symm z) T ![v i, v j] =
          (1 / 2 : ℝ) • kernelAct (hodgeKernel (s * Real.sqrt A.det) A⁻¹
            (unitVec i) (unitVec j)) U := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro a z c hz T A v U s i j
  let q := c.symm z
  have hi : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hz
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h
  obtain ⟨e, he⟩ := hi
  have hv (k : Fin 4) : v k = e (axis k) := by
    calc
      _ = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z (axis k) := by
        simp only [v, chartFrame, c, axis, EuclideanSpace.basisFun_apply]
        rfl
      _ = e (axis k) := (DFunLike.congr_fun he (axis k)).symm
  have hA : (fun a b => g.tensor q (e (axis a)) (e (axis b)) : FourArray) = A := by
    ext k l
    change g.tensor q (e (axis k)) (e (axis l)) = g.tensor q (v k) (v l)
    rw [← hv, ← hv]
  have hAP : Matrix.PosDef (fun a b => g.tensor q (e (axis a)) (e (axis b)) : FourArray) := by
    rw [hA]
    exact ChartLeviCivita.chartMetric_posDef g a z hz
  have hve : (fun k => e (axis k)) = v := funext fun k => (hv k).symm
  have hVolume := physical_volume_coefficient_in_actual_axes G g q e hAP
    (native_ambient_inclusion_orientation_ne_zero G q)
  have h := native_hodge_rows_in_physical_axes G g q e T hAP
    (if 0 < ASDGeometry.orientationForm G q (fun k => e (axis k)) then 1 else -1)
    hVolume i j
  have h1 : ASDGeometry.hodgeAt G g q T ![v i, v j] =
      (s * Real.sqrt A.det) • coordinateHodge A⁻¹ U (unitVec i) (unitVec j) := by
    change ASDGeometry.hodgeAt G g q T ![e (axis i), e (axis j)] =
      ((if 0 < ASDGeometry.orientationForm G q (fun k => e (axis k)) then 1 else -1) *
        Real.sqrt (Matrix.det (fun k l => g.tensor q (e (axis k)) (e (axis l)) : FourArray))) •
        coordinateHodge (fun k l => g.tensor q (e (axis k)) (e (axis l)) : FourArray)⁻¹
          (fun k l => T ![e (axis k), e (axis l)]) (unitVec i) (unitVec j) at h
    have hre : (fun k l => T ![e (axis k), e (axis l)]) = U := by
      funext k l
      rw [← hv k, ← hv l]
    rw [hA, hre, hve, ← hv i, ← hv j] at h
    exact h
  exact h1.trans ((half_kernel_matches_signed_hodge A⁻¹ (s * Real.sqrt A.det) U
    (fun k l => alternating_swap T (v k) (v l)) (unitVec i) (unitVec j)).symm)

end ExactChartHodge

section OrderedIndexPairs

private abbrev Index4 := Fin 4
private abbrev OrderedPair := Index4 × Index4

private def dualOrderedPair : OrderedPair → OrderedPair := fun p =>
  (![![(0,0), (2,3), (3,1), (1,2)],
     ![(3,2), (1,1), (0,3), (2,0)],
     ![(1,3), (3,0), (2,2), (0,1)],
     ![(2,1), (0,2), (1,0), (3,3)]] : Index4 → Index4 → OrderedPair) p.1 p.2

private theorem dualOrderedPair_canonical (j : Fin 6) :
    dualOrderedPair (ASDGeometry.pairFirst j, ASDGeometry.pairSecond j) =
      (ASDGeometry.pairFirst (ASDGeometry.complementaryPair j),
        ASDGeometry.pairSecond (ASDGeometry.complementaryPair j)) := by
  fin_cases j <;> rfl

private theorem dualOrderedPair_swap (a b : Index4) :
    dualOrderedPair (b,a) = (dualOrderedPair (a,b)).swap := by
  fin_cases a <;> fin_cases b <;> rfl

private abbrev IndexWord (k : ℕ) := Fin (CovariantSobolev.tensorRank 2 k) → Index4

end OrderedIndexPairs

section ActualTangentOrientation

set_option linter.style.haveILetI false
open Module

open private axis evaluated_top_form_basis_det chartFrameAt chartFrameAt_eq_symmL
  actual_chart_orientation_coefficient_regular open_immersion_has_invertible_differential
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private def metricOrientationSign {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) : ℝ :=
  if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then 1 else -1

private theorem chartOrientation_regular
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ a : ASDGeometry.Complement G,
      let c := extChartAt (𝓡 4) a
      let o : Model 4 → ℝ := fun z => ASDGeometry.orientationForm G (c.symm z) (chartFrame a z)
      ∀ x ∈ c.target, o x ≠ 0 ∧ ContinuousAt o x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a c o x hx
  let I := 𝓘(ℝ, Model 4)
  let incl : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let f := incl ∘ c.symm
  have hc : ContMDiffOn I (𝓡 4) ∞ c.symm c.target := contMDiffOn_extChartAt_symm a
  have hct : IsOpen c.target := isOpen_extChartAt_target a
  have hincl : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
  have hInc (q : ASDGeometry.Complement G) : (mfderiv (𝓡 4) (𝓡 4) incl q).IsInvertible := by
    have himm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ incl q :=
      IsImmersionAtOfComplement.of_opens G.complementOpen q
    exact open_immersion_has_invertible_differential incl
      G.complementOpen.isOpen.isOpenEmbedding_subtypeVal q himm.isImmersionAt
  have hDiff (y : Model 4) (hy : y ∈ c.target) :
      mfderiv I (𝓡 4) f y =
        (mfderiv (𝓡 4) (𝓡 4) incl (c.symm y)).comp (mfderiv I (𝓡 4) c.symm y) :=
    mfderiv_comp y (hincl.contMDiffAt.mdifferentiableAt (by simp))
      (((hc y hy).contMDiffAt (hct.mem_nhds hy)).mdifferentiableAt (by simp))
  have hInv (y : Model 4) (hy : y ∈ c.target) : (mfderiv I (𝓡 4) f y).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hy
    rw [hDiff y hy]
    exact (hInc (c.symm y)).comp
      (by simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h)
  let rho (y : Model 4) := G.ambientOrientation.topForm (f y)
    (fun i => mfderiv I (𝓡 4) f y (axis i))
  have hR := actual_chart_orientation_coefficient_regular G.ambientOrientation f c.target hct
    (hincl.comp_contMDiffOn hc) hInv x hx
  have heq (y : Model 4) (hy : y ∈ c.target) : o y = rho y := by
    change G.ambientOrientation.topForm (f y)
      (fun i => mfderiv (𝓡 4) (𝓡 4) incl (c.symm y) (chartFrame a y i)) = _
    unfold rho
    congr 1
    funext i
    rw [hDiff y hy]
    simp only [chartFrame, axis, EuclideanSpace.basisFun_apply]
    rfl
  have hN : o =ᶠ[𝓝 x] rho := by
    filter_upwards [hct.mem_nhds hx] with y hy
    exact heq y hy
  exact ⟨fun h => hR.1 ((heq x hx).symm.trans h),
    hR.2.congr_of_eventuallyEq hN⟩

private theorem chartOrientation_sign_eventually
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      let c := extChartAt (𝓡 4) a
      let o : Model 4 → ℝ := fun y => ASDGeometry.orientationForm G (c.symm y) (chartFrame a y)
      z ∈ c.target →
      (fun y => if 0 < o y then (1 : ℝ) else -1) =ᶠ[𝓝 z]
        (fun _ => if 0 < o z then (1 : ℝ) else -1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a z c o hz
  obtain ⟨hne,hc⟩ := chartOrientation_regular G a z hz
  rcases lt_or_gt_of_ne hne with hN | hP
  · filter_upwards [hc.tendsto (gt_mem_nhds hN)] with y hy
    exact (ite_eq_right (not_lt_of_ge hy.le)).trans
      (ite_eq_right (not_lt_of_ge hN.le)).symm
  · filter_upwards [hc.tendsto (lt_mem_nhds hP)] with y hy
    exact (ite_eq_left hy).trans (ite_eq_left hP).symm

end ActualTangentOrientation

section ActualAdjointDerivative

set_option linter.style.haveILetI false
open Bundle

open private adjoint_nativeConnection_localFrame_formula from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

private theorem adjoint_chartDomain_isOpen :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      IsOpen (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) a)
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet

private theorem adjoint_frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r)
      (x : ASDGeometry.Complement G),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet →
      CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x =
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).localFrame b l x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r q b l x hx
  simp only [CovariantWeakSobolev.frameSection,
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hx,
    Trivialization.basisAt, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]

private theorem adjoint_frameSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r q b l
  apply ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).contMDiffOn_localFrame_baseSet ∞ b l).congr
  intro x hx
  rw [adjoint_frameSection_eq_localFrame E J q b l x hx]

private def adjointCoordSection :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G) (β : Fin p → Index4), ASDAdjoint.Section E := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro p T a β x
  exact T x (fun j => KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField (𝓡 4) a
    (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)

private theorem adjoint_firstTensor_coefficient :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a → ∀ (i : Index4) (β : Fin p → Index4) (l : Fin r),
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) a (Fin.cons i β) l z =
        fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel
          D.val b a i l c z * CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β c z) -
        ∑ t : Fin p, ∑ j : Index4,
          CovariantSobolev.christoffel g a z j i (β t) *
            CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a (Function.update β t j) l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D r p b T hT a z hz i β l
  classical
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let q := e.symm z
  let Y : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun j => KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField (𝓡 4) a
      (EuclideanSpace.basisFun (Fin 4) ℝ j)
  have hq : q ∈ e.source := e.map_target hz.1
  have hYsmooth (k : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) e.source :=
    fun x hx => (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt
  have hYdiff (k : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    ((hYsmooth k q hq).contMDiffAt ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hCoordLocal {m : ℕ} (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) m)
      (γ : Fin m → Index4) (c : Fin r) (y : Model 4)
      (hy : y ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) :
      t.localFrameCoeff (𝓡 4) b c (e.symm y) (adjointCoordSection E S a γ (e.symm y)) =
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b S a γ c y := by
    have h := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
      (s := adjointCoordSection E S a γ) hy.2 (i := c)
    simpa only [adjointCoordSection, CovariantWeakSobolev.tensorCoefficient, e, t,
      KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hy.1,
      chartFrame] using h
  have hSecSmooth : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, adjointCoordSection E T a β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) e.source :=
    AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT e.source
      (isOpen_extChartAt_source (I := 𝓡 4) a) (fun j => Y (β j)) (fun j => hYsmooth (β j))
  have hSecDiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, adjointCoordSection E T a β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    ((hSecSmooth q hq).contMDiffAt ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hFirstFrame :
      AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
        (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j))) =
      D.val (adjointCoordSection E T a β) q (chartFrame a z i) -
        ∑ j : Fin p, ∑ k : Index4, CovariantSobolev.christoffel g a z k i (β j) •
          adjointCoordSection E T a (Function.update β j k) q := by
    let X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
      Fin.cons (Y i) (fun j => Y (β j))
    have hX (k : Fin (p + 1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hYdiff i
      · exact hYdiff (β j)
    have hs := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT q X hX
    have hc (j : Fin p) :
        T q (fun k => Function.update (fun u => Y (β u)) j
          (CovariantSobolev.leviCivitaFormula g (Y (β j)) (Y i)) k q) =
        ∑ k : Index4, CovariantSobolev.christoffel g a z k i (β j) •
          adjointCoordSection E T a (Function.update β j k) q := by
      let v := fun k => Y (β k) q
      let w := CovariantSobolev.leviCivitaFormula g (Y (β j)) (Y i) q
      have hu : (fun k => Function.update (fun u => Y (β u)) j
          (CovariantSobolev.leviCivitaFormula g (Y (β j)) (Y i)) k q) = Function.update v j w := by
        funext k; by_cases hk : k = j <;> simp [hk, v, w]
      have hw : w = ∑ k : Index4, CovariantSobolev.christoffel g a z k i (β j) • Y k q := by
        rw [show w = _ from EndTensorChartWeakGreen.chartCoordinate_leviCivita g a z hz.1 i (β j)]
        apply Finset.sum_congr rfl
        intro k _
        rw [show Y k q = chartFrame a z k from
          KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1]
      rw [hu, hw]
      change (T q).toMultilinearMap (Function.update v j _) = _
      rw [MultilinearMap.map_update_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [MultilinearMap.map_update_smul]
      congr 1
      apply congrArg (T q)
      funext u
      by_cases hk : u = j <;> simp [hk, v, Y]
    have htuple : (fun k => X k q) = Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;>
        exact KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
    rw [htuple] at hs
    simp only [CovariantSobolev.covariantStep, X, Fin.cons_zero, Fin.cons_succ] at hs
    simp_rw [hc] at hs
    have hYi : Y i q = chartFrame a z i :=
      KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
    rw [hYi] at hs
    exact hs.symm
  have hcoe := hCoordLocal (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) (Fin.cons i β) l z hz
  have htuple : (fun j : Fin (p + 1) => Y ((Fin.cons i β : Fin (p + 1) → Index4) j) q) =
      Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;>
      exact KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
  have hLHS : CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) a (Fin.cons i β) l z =
      t.localFrameCoeff (𝓡 4) b l q (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
        (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)))) := by
    rw [← hcoe, ← htuple]; rfl
  rw [hLHS, hFirstFrame]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hConn : t.localFrameCoeff (𝓡 4) b l q (D.val (adjointCoordSection E T a β) q (chartFrame a z i)) =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      ∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel D.val b a i l c z *
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β c z := by
    have hYi : Y i q = chartFrame a z i :=
      KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
    rw [← hYi, adjoint_nativeConnection_localFrame_formula E J A D a q b hz.2 _ hSecDiff (Y i q) l]
    have hDeriv : mvfderiv (𝓡 4) (fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) q (Y i q) =
        fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
      have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ)
          (fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) q :=
        mdifferentiableAt_localFrameCoeff b hz.2 hSecDiff l
      have hc := EndTensorChartWeakGreen.scalarCoordinate_chain a
        (fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) z hz.1 hf
        (EuclideanSpace.basisFun (Fin 4) ℝ i)
      have hev : ((fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) ∘ e.symm) =ᶠ[nhds z]
          CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l := by
        filter_upwards [(adjoint_chartDomain_isOpen E J a).mem_nhds hz] with y hy
        exact hCoordLocal T β l y hy
      rw [hev.fderiv_eq] at hc
      exact hc
    rw [hDeriv]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    have hEqFrame : D.val (t.localFrame b c) q =
        D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c) q := by
      have hs1 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, t.localFrame b c y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        ((t.contMDiffOn_localFrame_baseSet ∞ b c).contMDiffAt (t.open_baseSet.mem_nhds hz.2)).mdifferentiableAt (by simp)
      have hs2 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c y⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        ((adjoint_frameSection_contMDiffOn E J a b c).contMDiffAt (t.open_baseSet.mem_nhds hz.2)).mdifferentiableAt (by simp)
      apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs1 hs2 Filter.univ_mem
      filter_upwards [t.open_baseSet.mem_nhds hz.2] with y hy
      exact (adjoint_frameSection_eq_localFrame E J a b c y hy).symm
    have hc1 : t.localFrameCoeff (𝓡 4) b l q (D.val (t.localFrame b c) q (Y i q)) =
        CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel D.val b a i l c z := by
      rw [hEqFrame]
      have hcf := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
        (s := fun y => D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c) y (Y i y))
        hz.2 (i := l)
      simpa only [CovariantWeakSobolev.connectionCoefficient, chartFrame, q, e, t, hYi] using hcf
    rw [hc1, hCoordLocal T β c z hz]
  rw [hConn]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hCoordLocal T (Function.update β j k) l z hz]

end ActualAdjointDerivative

private abbrev actualTangentNorm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (q : M) : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
  inferInstanceAs (NormedAddCommGroup (Model 4))

attribute [local instance] actualTangentNorm

private abbrev actualTangentNormed {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (q : M) : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
  inferInstanceAs (NormedSpace ℝ (Model 4))

attribute [local instance] actualTangentNormed

private theorem actualTangentFinite {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (q : M) : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model 4))

attribute [local instance] actualTangentFinite

section ActualAlternation

set_option linter.style.haveILetI false
open Module

open private alternating_swap from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private abbrev pairSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem swap_pair_value {X : Type*} (x y : X) :
    ![x,y] ∘ pairSwap = ![y,x] := by
  funext i
  fin_cases i <;> rfl

private theorem pair_vector {X : Type*} (v : Fin 2 → X) :
    ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

private def alternateTensorCLM {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (X [×2]→L[ℝ] V) →L[ℝ] (X [×2]→L[ℝ] V) :=
  (1 / 2 : ℝ) •
    (ContinuousLinearMap.id ℝ _ -
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ X V pairSwap).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem alternateTensor_value {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : X [×2]→L[ℝ] V) (v : Fin 2 → X) :
    alternateTensorCLM T v = (1/2 : ℝ) • (T v - T (v ∘ pairSwap)) := by
  rfl

private def alternateForm {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : X [×2]→L[ℝ] V) :
    X [⋀^Fin 2]→L[ℝ] V where
  toContinuousMultilinearMap := alternateTensorCLM T
  map_eq_zero_of_eq' := by
    intro v i j heq hne
    change alternateTensorCLM T v = 0
    have hij : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact heq
      · exact heq.symm
      · exact (hne rfl).elim
    have hswap : v ∘ pairSwap = v := by
      rw [← pair_vector v, swap_pair_value]
      rw [hij]
    rw [alternateTensor_value, hswap, sub_self, smul_zero]

private def prependToPair {X : Type*} :
    ∀ k, (Fin k → X) → X → X → Fin (CovariantSobolev.tensorRank 2 k) → X
  | 0, _, a, b => ![a,b]
  | k+1, p, a, b => Fin.cons (p 0) (prependToPair k (Fin.tail p) a b)

private def tensorSlice {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k, (X [×CovariantSobolev.tensorRank 2 k]→L[ℝ] V) → (Fin k → X) → (X [×2]→L[ℝ] V)
  | 0, S, _ => S
  | k+1, S, p => tensorSlice k (S.curryLeft (p 0)) (Fin.tail p)

private theorem tensorSlice_value {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (T : X [×CovariantSobolev.tensorRank 2 k]→L[ℝ] V)
    (p : Fin k → X) (a b : X) :
    tensorSlice k T p ![a,b] = T (prependToPair k p a b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tensorSlice, ih, ContinuousMultilinearMap.curryLeft_apply, prependToPair]
    rfl

end ActualAlternation

section ActualMetricRows

set_option linter.style.haveILetI false
open Module CovariantSobolev PhysicalTangentMetric.PhysicalTangent
open scoped MatrixOrder InnerProductSpace

open private axis evaluated_top_form_basis_det inverse_sqrt_gram hodge_in_physical_axes alternating_swap
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem metric_rows_hodge
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (g : ASDGeometry.Metric G) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G)
      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V) (i j : Fin 4),
      let e := metricFrame g q
      let k := dualOrderedPair (i,j)
      ASDGeometry.hodgeAt G g q F ![e i,e j] = metricOrientationSign G q • F ![e k.1,e k.2] := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q F i j v k
  classical
  let ONB := CFCMetricReadout.originalMetricONB g q
  let e := ONB.repr.symm.toContinuousLinearEquiv.trans (toNativeCL g q)
  have he (i : Fin 4) : e (axis i) = v i := by
    have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
    have haxis : axis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
      simp only [axis, EuclideanSpace.basisFun_apply]
    change toNative g q (ONB.repr.symm (axis i)) = v i
    rw [haxis, EuclideanSpace.basisFun_apply, ONB.repr_symm_single, h,
      LinearEquiv.apply_symm_apply]
  let A : FourArray := fun i j => g.tensor q (e (axis i)) (e (axis j))
  have hA : A = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change g.tensor q (e (axis i)) (e (axis j)) = _
    rw [he, he]
    have hv (l : Fin 4) : v l = (ONB l).val := by
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) l]
      rfl
    rw [hv, hv, ← inner_eq_g]
    exact ONB.inner_eq_ite i j
  have hPos : A.PosDef := hA ▸ Matrix.PosDef.one
  let B := CovariantSobolev.metricGram g q
  let Q := (CFC.sqrt B)⁻¹
  have hColumn (i j : Fin 4) : (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i = Q i j := by
    rw [he j]
    change (ASDGeometry.tangentCoordinates G q
      (∑ l, Q l j • CovariantSobolev.tangentFrame q l)).ofLp i = _
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply,
      Finset.sum_apply, CovariantSobolev.tangentFrame]
    have hc : ASDGeometry.tangentCoordinates G q = CovariantSobolev.tangentCoordinates q := rfl
    rw [hc]
    simp only [ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.basisFun_apply]
    simp [mul_ite]
  have hV : ASDGeometry.volumeCoefficient G g q *
      (Matrix.det fun i j : Fin 4 => (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i) =
        metricOrientationSign G q * Real.sqrt A.det := by
    have hQ : Real.sqrt B.det * Q.det = 1 :=
      (inverse_sqrt_gram B (CFCMetricReadout.metricGram_posDef g q)).2
    have hM : (fun i j : Fin 4 => (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i) = Q :=
      funext fun i => funext fun j => hColumn i j
    rw [hM,hA,Matrix.det_one,Real.sqrt_one,mul_one]
    change (metricOrientationSign G q * Real.sqrt B.det) * Q.det = metricOrientationSign G q
    rw [mul_assoc, hQ, mul_one]
  have hRow (l : Fin 6) :
      ASDGeometry.hodgeAt G g q F ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)] =
        metricOrientationSign G q • F
          ![v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
            v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] := by
    have h := hodge_in_physical_axes G g q e F hPos (metricOrientationSign G q) hV l
    change _ = metricOrientationSign G q • (∑ j : Fin 6,
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l j • _) at h
    rw [hA] at h
    simpa only [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,he] using h
  have hOrd (k : Fin 6) :
      ASDGeometry.hodgeAt G g q F ![v (ASDGeometry.pairFirst k),v (ASDGeometry.pairSecond k)] =
        metricOrientationSign G q • F
          ![v (dualOrderedPair (ASDGeometry.pairFirst k, ASDGeometry.pairSecond k)).1,
            v (dualOrderedPair (ASDGeometry.pairFirst k, ASDGeometry.pairSecond k)).2] := by
    rw [dualOrderedPair_canonical]
    exact hRow k
  have hRev (k : Fin 6) :
      ASDGeometry.hodgeAt G g q F ![v (ASDGeometry.pairSecond k),v (ASDGeometry.pairFirst k)] =
        metricOrientationSign G q • F
          ![v (dualOrderedPair (ASDGeometry.pairSecond k, ASDGeometry.pairFirst k)).1,
            v (dualOrderedPair (ASDGeometry.pairSecond k, ASDGeometry.pairFirst k)).2] := by
    rw [dualOrderedPair_swap]
    let u := dualOrderedPair (ASDGeometry.pairFirst k, ASDGeometry.pairSecond k)
    change ASDGeometry.hodgeAt G g q F ![v (ASDGeometry.pairSecond k),v (ASDGeometry.pairFirst k)] =
      metricOrientationSign G q • F ![v u.2,v u.1]
    rw [alternating_swap (ASDGeometry.hodgeAt G g q F)
      (v (ASDGeometry.pairFirst k)) (v (ASDGeometry.pairSecond k)),
      alternating_swap F (v u.1) (v u.2), smul_neg]
    exact congrArg Neg.neg (hOrd k)
  have hDiag (i : Fin 4) : dualOrderedPair (i,i) = (i,i) := by fin_cases i <;> rfl
  have hZero (i : Fin 4) :
      ASDGeometry.hodgeAt G g q F ![v i,v i] = metricOrientationSign G q • F ![v i,v i] := by
    rw [(ASDGeometry.hodgeAt G g q F).map_eq_zero_of_eq ![v i,v i] (i := 0) (j := 1) (by rfl) (by decide),
      F.map_eq_zero_of_eq ![v i,v i] (i := 0) (j := 1) (by rfl) (by decide), smul_zero]
  change ASDGeometry.hodgeAt G g q F ![v i,v j] =
    metricOrientationSign G q • F ![v (dualOrderedPair (i,j)).1,v (dualOrderedPair (i,j)).2]
  have hCover : ∀ a b : Fin 4, a = b ∨
      (∃ n : Fin 6, a = ASDGeometry.pairFirst n ∧ b = ASDGeometry.pairSecond n) ∨
      (∃ n : Fin 6, a = ASDGeometry.pairSecond n ∧ b = ASDGeometry.pairFirst n) := by decide
  rcases hCover i j with rfl | ⟨n,rfl,rfl⟩ | ⟨n,rfl,rfl⟩
  · rw [hDiag]
    exact hZero i
  · exact hOrd n
  · exact hRev n

end ActualMetricRows

section TailProjectionAlgebra

set_option maxHeartbeats 550000
set_option linter.style.haveILetI false

open private unitVec mulVec_unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem fourDet_last_swap (x y v w : FourVector) :
    fourDet x y w v = -fourDet x y v w := by
  have h : fourRows x y w v = (fourRows x y v w).submatrix
      (Equiv.swap (2 : Fin 4) 3) id := by
    ext i j
    fin_cases i <;> rfl
  rw [fourDet, h, Matrix.det_permute]
  simp [fourDet, show (2 : Fin 4) ≠ 3 by decide]

private theorem hodgeKernel_skew_input (ρ : ℝ) (R : FourArray) (x y : FourVector) (i j : Fin 4) :
    hodgeKernel ρ R x y j i = -hodgeKernel ρ R x y i j := by
  unfold hodgeKernel
  rw [fourDet_last_swap x y (matrixColumn R i) (matrixColumn R j), mul_neg]

private theorem kernel_acts_on_alternation (ρ : ℝ) (R : FourArray) (x y : FourVector)
    (U : Fin 4 → Fin 4 → ℝ) :
    kernelAct (hodgeKernel ρ R x y) (fun i j => (1/2 : ℝ) * (U i j - U j i)) =
      kernelAct (hodgeKernel ρ R x y) U := by
  let K := hodgeKernel ρ R x y
  have h : (∑ i, ∑ j, K i j * U j i) = -(∑ i, ∑ j, K i j * U i j) := by
    calc
      _ = ∑ i, ∑ j, K j i * U i j := Finset.sum_comm
      _ = ∑ i, ∑ j, -(K i j * U i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [show K j i = -K i j from hodgeKernel_skew_input ρ R x y i j, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  change (∑ i, ∑ j, K i j * ((1/2 : ℝ) * (U i j - U j i))) = ∑ i, ∑ j, K i j * U i j
  have hi (a b : Fin 4) : K a b * ((1/2 : ℝ) * (U a b - U b a)) =
      (1/2 : ℝ) * (K a b * U a b - K a b * U b a) := by ring
  simp only [hi, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
  ring

private theorem basis_vector_sum (x : FourVector) :
    (∑ i : Fin 4, x i • unitVec i) = x := by
  funext j
  simp [unitVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

private theorem det_row_smul_sum (M : FourArray) (j : Fin 4) (s : Finset (Fin 4))
    (c : FourVector) (v : Fin 4 → FourVector) :
    (M.updateRow j (∑ i ∈ s, c i • v i)).det = ∑ i ∈ s, c i * (M.updateRow j (v i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero j (fun k => by simp [Matrix.updateRow_self])
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih,
      Finset.sum_insert ha]

private theorem kernel_first_basis_sum (ρ : ℝ) (R : FourArray) (x y : FourVector)
    (U : Fin 4 → Fin 4 → ℝ) :
    kernelAct (hodgeKernel ρ R x y) U =
      ∑ i, x i * kernelAct (hodgeKernel ρ R (unitVec i) y) U := by
  have hDet (a b : Fin 4) :
      fourDet x y (matrixColumn R a) (matrixColumn R b) =
        ∑ i, x i * fourDet (unitVec i) y (matrixColumn R a) (matrixColumn R b) := by
    let M := fourRows x y (matrixColumn R a) (matrixColumn R b)
    have h₁ (v : FourVector) : Matrix.updateRow M 0 v = fourRows v y
        (matrixColumn R a) (matrixColumn R b) := update_four_row_zero _ _ _ _ _
    have hM : (fun v : FourVector => (M.updateRow 0 v).det) x =
        (fun v : FourVector => (M.updateRow 0 v).det) (∑ i : Fin 4, x i • unitVec i) :=
      congrArg (fun v : FourVector => (M.updateRow 0 v).det) (basis_vector_sum x).symm
    change (M.updateRow 0 x).det = (M.updateRow 0 (∑ i : Fin 4, x i • unitVec i)).det at hM
    rw [det_row_smul_sum] at hM
    simpa only [h₁, fourDet] using hM
  let F (a b i : Fin 4) := ρ * (x i * fourDet (unitVec i) y (matrixColumn R a) (matrixColumn R b)) * U a b
  have hExpand : kernelAct (hodgeKernel ρ R x y) U = ∑ a, ∑ b, ∑ i, F a b i := by
    unfold kernelAct
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hodgeKernel, hDet a b]
    simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rfl
  rw [hExpand]
  have hOrder : (∑ a, ∑ b, ∑ i, F a b i) = ∑ i, ∑ a, ∑ b, F a b i := by
    calc
      _ = ∑ a, ∑ i, ∑ b, F a b i :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  change (∑ a, ∑ b, ∑ i, F a b i) = _
  rw [hOrder]
  apply Finset.sum_congr rfl
  intro i _
  simp only [kernelAct, hodgeKernel, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [F]
  ring

private theorem kernel_second_basis_sum (ρ : ℝ) (R : FourArray) (x y : FourVector)
    (U : Fin 4 → Fin 4 → ℝ) :
    kernelAct (hodgeKernel ρ R x y) U =
      ∑ i, y i * kernelAct (hodgeKernel ρ R x (unitVec i)) U := by
  have hDet (a b : Fin 4) :
      fourDet x y (matrixColumn R a) (matrixColumn R b) =
        ∑ i, y i * fourDet x (unitVec i) (matrixColumn R a) (matrixColumn R b) := by
    let M := fourRows x y (matrixColumn R a) (matrixColumn R b)
    have h₁ (v : FourVector) : Matrix.updateRow M 1 v = fourRows x v
        (matrixColumn R a) (matrixColumn R b) := update_four_row_one _ _ _ _ _
    have hM : (fun v : FourVector => (M.updateRow 1 v).det) y =
        (fun v : FourVector => (M.updateRow 1 v).det) (∑ i : Fin 4, y i • unitVec i) :=
      congrArg (fun v : FourVector => (M.updateRow 1 v).det) (basis_vector_sum y).symm
    change (M.updateRow 1 y).det = (M.updateRow 1 (∑ i : Fin 4, y i • unitVec i)).det at hM
    rw [det_row_smul_sum] at hM
    simpa only [h₁, fourDet] using hM
  let F (a b i : Fin 4) := ρ * (y i * fourDet x (unitVec i) (matrixColumn R a) (matrixColumn R b)) * U a b
  have hExpand : kernelAct (hodgeKernel ρ R x y) U = ∑ a, ∑ b, ∑ i, F a b i := by
    unfold kernelAct
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hodgeKernel, hDet a b]
    simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rfl
  rw [hExpand]
  have hOrder : (∑ a, ∑ b, ∑ i, F a b i) = ∑ i, ∑ a, ∑ b, F a b i := by
    calc
      _ = ∑ a, ∑ i, ∑ b, F a b i :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  change (∑ a, ∑ b, ∑ i, F a b i) = _
  rw [hOrder]
  apply Finset.sum_congr rfl
  intro i _
  simp only [kernelAct, hodgeKernel, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [F]
  ring

private def chartPairProject (ρ : ℝ) (R : FourArray) (i j : Fin 4) :
    (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun U := (1/4 : ℝ) * ((U i j - U j i) + kernelAct (hodgeKernel ρ R (unitVec i) (unitVec j)) U)
  map_add' U V := by
    simp only [Pi.add_apply, kernelAct, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c U := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, kernelAct]
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
    ring

private theorem chartPairProject_line_rule {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
    ∀ (l : Fin 4) (s : ℝ) (U : Model 4 → Fin 4 → Fin 4 → ℝ),
      (∀ i j, DifferentiableAt ℝ (fun y => U y i j) z) →
    let e := EuclideanSpace.basisFun (Fin 4) ℝ l
    let A := CovariantSobolev.chartMetric g a
    let ρ (y : Model 4) := s * Real.sqrt (A y).det
    let B : FourArray := fun j k => CovariantSobolev.christoffel g a z j l k
    let δU (i j : Fin 4) := fderiv ℝ (fun y => U y i j) z e
    let V := fun i j => chartPairProject (ρ z) (A z)⁻¹ i j (U z)
    ∀ i j : Fin 4, HasDerivAt
      (fun t : ℝ => chartPairProject (ρ (z + t • e)) (A (z + t • e))⁻¹ i j (U (z + t • e)))
      (tailConnection B V i j +
        chartPairProject (ρ z) (A z)⁻¹ i j (fun a b => δU a b - tailConnection B (U z) a b)) 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a z hz l s U hU e A ρ B δU V i j
  let path (t : ℝ) := z + t • e
  have hp : HasDerivAt path e 0 := by
    simpa only [path, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hd (i j : Fin 4) : HasDerivAt (fun t => U (path t) i j) (δU i j) 0 := by
    have hh : HasFDerivAt (fun y => U y i j) (fderiv ℝ (fun y => U y i j) z) (path 0) := by
      simpa [path] using (hU i j).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hp
  have hK := original_chart_hodge_line_rule g a z hz l s U hU (unitVec i) (unitVec j)
  let H := fun i j => kernelAct (hodgeKernel (ρ z) (A z)⁻¹ (unitVec i) (unitVec j)) (U z)
  have h1 : kernelAct (hodgeKernel (ρ z) (A z)⁻¹ (B *ᵥ unitVec i) (unitVec j)) (U z) =
      ∑ k, B k i * H k j := by
    rw [kernel_first_basis_sum, mulVec_unitVec]
  have h2 : kernelAct (hodgeKernel (ρ z) (A z)⁻¹ (unitVec i) (B *ᵥ unitVec j)) (U z) =
      ∑ k, B k j * H i k := by
    rw [kernel_second_basis_sum, mulVec_unitVec]
  change HasDerivAt (fun t : ℝ => kernelAct (hodgeKernel (ρ (path t)) (A (path t))⁻¹
    (unitVec i) (unitVec j)) (U (path t))) _ 0 at hK
  rw [h1, h2] at hK
  apply ((((hd i j).sub (hd j i)).add hK).const_smul (1/4 : ℝ)).congr_deriv
  change (1/4 : ℝ) * (_ + _) = _
  simp only [V, tailConnection, smul_eq_mul, chartPairProject, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [show ∀ (c F : ℝ), c * (1/4 * F) = 1/4 * (c * F) by intro c F; ring,
    ← Finset.mul_sum]
  ring

end TailProjectionAlgebra

section OrderedTailRecurrence

private theorem cons_prependToPair {X : Type*} (k : ℕ) (x : X) (p : Fin k → X) (a b : X) :
    prependToPair (k+1) (Fin.cons x p) a b = Fin.cons x (prependToPair k p a b) := by
  simp only [prependToPair, Fin.cons_zero, Fin.tail_cons]

private theorem firstPair_prefix_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : FourArray) (k : ℕ) (V : IndexWord k → Y) (p : Fin k → Fin 4) (i j : Fin 4) :
    (∑ t : Fin (CovariantSobolev.tensorRank 2 k), ∑ l : Fin 4,
      B l (prependToPair k p i j t) • V (Function.update (prependToPair k p i j) t l)) =
    (∑ t : Fin k, ∑ l : Fin 4, B l (p t) • V (prependToPair k (Function.update p t l) i j)) +
      tailConnection B (fun i j => V (prependToPair k p i j)) i j := by
  classical
  induction k with
  | zero =>
    change (∑ t : Fin 2, ∑ l : Fin 4, B l (![i,j] t) • V (Function.update ![i,j] t l)) =
      _ + tailConnection B (fun i j => V ![i,j]) i j
    have h₀ (l : Fin 4) : Function.update ![i,j] 0 l = ![l,j] := by
      funext t
      fin_cases t <;> simp
    have h₁ (l : Fin 4) : Function.update ![i,j] 1 l = ![i,l] := by
      funext t
      fin_cases t <;> simp
    simp [Fin.sum_univ_two, h₀, h₁, tailConnection]
  | succ k ih =>
    rw [← Fin.cons_self_tail p]
    rw [cons_prependToPair]
    change (∑ t : Fin (CovariantSobolev.tensorRank 2 k + 1), ∑ l : Fin 4,
      B l ((Fin.cons (p 0) (prependToPair k (Fin.tail p) i j) :
        Fin (CovariantSobolev.tensorRank 2 k + 1) → Fin 4) t) •
          V (Function.update (Fin.cons (p 0) (prependToPair k (Fin.tail p) i j)) t l)) = _
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => arg 1; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update, Fin.update_cons_zero,
      cons_prependToPair, tailConnection]
    have h := ih (fun v => V (Fin.cons (p 0) v)) (Fin.tail p)
    simp only [tailConnection] at h
    rw [h]
    abel

private theorem raw_covariant_tail_commutation
    {r k : ℕ} (J : Fin r → ℝ) (B : FourArray) (ρ : ℝ) (R : FourArray)
    (U δU δV : (Fin k → Fin 4) → Fin 4 → Fin 4 → Fin r → ℝ)
    (l : Fin r) (p : Fin k → Fin 4) (i j : Fin 4)
    (hδ : ∀ i j,
      δV p i j l =
        tailConnection B (fun x y => chartPairProject ρ R x y (fun a b => U p a b l)) i j +
          chartPairProject ρ R i j (fun a b =>
            δU p a b l - tailConnection B (fun x y => U p x y l) a b)) :
    let V := fun p i j l => chartPairProject ρ R i j (fun a b => U p a b l)
    δV p i j l + (∑ c : Fin r, J c * V p i j c) -
      ((∑ t : Fin k, ∑ w : Fin 4, B w (p t) * V (Function.update p t w) i j l) +
        tailConnection B (fun a b => V p a b l) i j) =
      chartPairProject ρ R i j (fun a b =>
        δU p a b l + (∑ c : Fin r, J c * U p a b c) -
          ((∑ t : Fin k, ∑ w : Fin 4, B w (p t) * U (Function.update p t w) a b l) +
            tailConnection B (fun x y => U p x y l) a b)) := by
  intro V
  let L := chartPairProject ρ R i j
  let C : Fin 4 → Fin 4 → ℝ := ∑ c : Fin r, J c • fun a b => U p a b c
  let P : Fin 4 → Fin 4 → ℝ :=
    ∑ t : Fin k, ∑ w : Fin 4, B w (p t) • fun a b => U (Function.update p t w) a b l
  let W := fun a b => tailConnection B (fun x y => U p x y l) a b
  have hc : (∑ c : Fin r, J c * V p i j c) = L C := by
    simp [C, V, L, map_sum, smul_eq_mul]
  have hp : (∑ t : Fin k, ∑ w : Fin 4, B w (p t) * V (Function.update p t w) i j l) = L P := by
    simp [P, V, L, map_sum, smul_eq_mul]
  have hLC : (fun a b => δU p a b l + (∑ c : Fin r, J c * U p a b c) -
          ((∑ t : Fin k, ∑ w : Fin 4, B w (p t) * U (Function.update p t w) a b l) +
            tailConnection B (fun x y => U p x y l) a b)) =
      (fun a b => δU p a b l) + C - (P + W) := by
    funext a b
    simp [C,P,W,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hδ i j,hc,hp,hLC]
  change _ + L ((fun a b => δU p a b l) - W) + L C - (L P + _) =
    L ((fun a b => δU p a b l) + C - (P + W))
  simp only [map_sub,map_add]
  ring

end OrderedTailRecurrence

section FiberTailProjection

set_option maxHeartbeats 550000
set_option linter.style.haveILetI false
open Module

open private unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem multilinear_finite (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] (n : ℕ) :
    FiniteDimensional ℝ (X [×n]→L[ℝ] V) :=
by
  let b := Module.finBasis ℝ X
  let L : (X [×n]→L[ℝ] V) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ X)) → V) := {
    toFun := fun T i => T (fun j => b (i j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  intro T U h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro i
  exact congrFun h i

private def fiberTailProjection {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
    (L : (X [×2]→L[ℝ] V) →L[ℝ] (X [×2]→L[ℝ] V)) :
    ∀ k, (X [×CovariantSobolev.tensorRank 2 k]→L[ℝ] V) →L[ℝ]
      (X [×CovariantSobolev.tensorRank 2 k]→L[ℝ] V)
  | 0 => L
  | k + 1 => by
    letI := multilinear_finite X V (CovariantSobolev.tensorRank 2 (k + 1))
    let F := fiberTailProjection L k
    exact (show (X [×CovariantSobolev.tensorRank 2 (k+1)]→L[ℝ] V) →ₗ[ℝ]
        (X [×CovariantSobolev.tensorRank 2 (k+1)]→L[ℝ] V) from
      {
        toFun := fun T => (F.comp T.curryLeft).uncurryLeft
        map_add' := by
          intro A B
          apply ContinuousMultilinearMap.ext
          intro v
          simp only [ContinuousLinearMap.uncurryLeft_apply, ContinuousLinearMap.comp_apply]
          have h : (A + B).curryLeft (v 0) = A.curryLeft (v 0) + B.curryLeft (v 0) := by
            ext w
            simp only [ContinuousMultilinearMap.curryLeft_apply, add_apply]
          rw [h, map_add, add_apply]
          rfl
        map_smul' := by
          intro c A
          apply ContinuousMultilinearMap.ext
          intro v
          simp only [ContinuousLinearMap.uncurryLeft_apply, ContinuousLinearMap.comp_apply,
            RingHom.id_apply]
          have h : (c • A).curryLeft (v 0) = c • (A.curryLeft (v 0)) := by
            ext w
            simp only [ContinuousMultilinearMap.curryLeft_apply, smul_apply]
          rw [h, map_smul, smul_apply]
          rfl
      }).toContinuousLinearMap

private theorem fiberTailProjection_value {X V : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ V] (L : (X [×2]→L[ℝ] V) →L[ℝ] (X [×2]→L[ℝ] V))
    (k : ℕ) (T : X [×CovariantSobolev.tensorRank 2 k]→L[ℝ] V)
    (p : Fin k → X) (a b : X) :
    fiberTailProjection L k T (prependToPair k p a b) = L (tensorSlice k T p) ![a,b] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((fiberTailProjection L k).comp (T.curryLeft)).uncurryLeft
      (Fin.cons (n := CovariantSobolev.tensorRank 2 k) (α := fun _ => X)
        (p 0) (prependToPair k (Fin.tail p) a b)) = _
    rw [ContinuousLinearMap.uncurryLeft_apply, Fin.cons_zero, Fin.tail_cons,
      ContinuousLinearMap.comp_apply, ih]
    rfl

private def hodgeProjectionAt {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ q : ASDGeometry.Complement G,
      let X := TangentSpace (𝓡 4) q
      (X [×2]→L[ℝ] V) →L[ℝ] (X [×2]→L[ℝ] V) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q X
  letI := multilinear_finite X V 2
  let P (T : X [×2]→L[ℝ] V) := ((1/2 : ℝ) • (alternateForm T +
    ASDGeometry.hodgeAt G g q (alternateForm T))).toContinuousMultilinearMap
  have hEval (T : X [×2]→L[ℝ] V) (v : Fin 2 → X) :
      P T v = (1/2 : ℝ) • (alternateTensorCLM T v +
        ∑ k : Fin 6, ASDGeometry.twoFormBasis G q k v •
          (ASDGeometry.volumeCoefficient G g q • ∑ i : Fin 4, ∑ j : Fin 4,
            ((ASDGeometry.metricGram G g q)⁻¹ (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) i *
              (ASDGeometry.metricGram G g q)⁻¹ (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) j) •
              alternateTensorCLM T ![ASDGeometry.tangentFrame G q i,ASDGeometry.tangentFrame G q j])) := by
    simp only [P, ContinuousAlternatingMap.toContinuousMultilinearMap_smul,
      smul_apply, ContinuousAlternatingMap.toContinuousMultilinearMap_add,
      add_apply, ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient]
    rfl
  exact (show (X [×2]→L[ℝ] V) →ₗ[ℝ] (X [×2]→L[ℝ] V) from {
    toFun := P
    map_add' T U := by
      apply ContinuousMultilinearMap.ext
      intro v
      simp only [hEval, map_add, add_apply, smul_add,
        Finset.sum_add_distrib]
      abel
    map_smul' c T := by
      apply ContinuousMultilinearMap.ext
      intro v
      simp only [RingHom.id_apply, hEval, map_smul, smul_apply,
        smul_comm _ c, ← Finset.smul_sum, ← smul_add]
  }).toContinuousLinearMap

private theorem hodgeProjectionAt_value {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (T : TangentSpace (𝓡 4) q [×2]→L[ℝ] V),
      hodgeProjectionAt g q T = ((1/2 : ℝ) • (alternateForm T +
        ASDGeometry.hodgeAt G g q (alternateForm T))).toContinuousMultilinearMap := by
  intros
  rfl

private theorem chartPairProject_native_read {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      let c := extChartAt (𝓡 4) a
      z ∈ c.target →
    ∀ (T : TangentSpace (𝓡 4) (c.symm z) [×2]→L[ℝ] V) (L : V →L[ℝ] ℝ) (i j : Fin 4),
      let A := CovariantSobolev.chartMetric g a z
      let v := chartFrame a z
      let s : ℝ := if 0 < ASDGeometry.orientationForm G (c.symm z) v then 1 else -1
      L (hodgeProjectionAt g (c.symm z) T ![v i,v j]) =
        chartPairProject (s * Real.sqrt A.det) A⁻¹ i j (fun a b => L (T ![v a,v b])) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a z c hz T L i j A v s
  let F := alternateForm T
  let ρ := s * Real.sqrt A.det
  let ker := hodgeKernel ρ A⁻¹ (unitVec i) (unitVec j)
  let U := fun a b => L (T ![v a,v b])
  have hv (a b : Fin 4) : L (F ![v a,v b]) = (1/2 : ℝ) * (U a b - U b a) := by
    change L (alternateTensorCLM T ![v a,v b]) = _
    rw [alternateTensor_value, swap_pair_value, map_smul, map_sub, smul_eq_mul]
  rw [hodgeProjectionAt_value]
  change L ((1/2 : ℝ) • (F ![v i,v j] + ASDGeometry.hodgeAt G g (c.symm z) F ![v i,v j])) =
    (1/4 : ℝ) * (U i j - U j i + kernelAct ker U)
  rw [original_hodge_reads_its_same_chart_kernel g a z hz F i j]
  change L ((1/2 : ℝ) • (F ![v i,v j] + (1/2 : ℝ) • kernelAct ker (fun x y => F ![v x,v y]))) =
    (1/4 : ℝ) * (U i j - U j i + kernelAct ker U)
  simp only [map_smul,map_add,smul_eq_mul]
  rw [kernelAct_map L, hv]
  simp_rw [hv]
  rw [kernel_acts_on_alternation]
  ring

end FiberTailProjection

section ActualCovariantHodgeJets

set_option linter.style.haveILetI false
open Module

private theorem adjoint_tensorCoefficient_diff
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      ∀ β l, DifferentiableAt ℝ (CovariantWeakSobolev.tensorCoefficient
        ASDAdjoint.AdjointModel b T a β l) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r p b T hT a z hz β l
  letI : FiniteDimensional ℝ ASDAdjoint.AdjointModel := b.finiteDimensional_of_finite
  have h := (b.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn (hT a β)
  apply ((h z hz).contDiffAt ((adjoint_chartDomain_isOpen E J a).mem_nhds hz)).differentiableAt
    (by simp)

private theorem original_jets_chart_hodge
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T V : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V),
      (∀ q, V q = hodgeProjectionAt g q (T q)) →
    ∀ k (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
    ∀ (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin ASDDomains.coefficientDimension),
      let c := extChartAt (𝓡 4) a
      let B := CovariantSobolev.chartMetric g a z
      let s : ℝ := if 0 < ASDGeometry.orientationForm G (c.symm z) (chartFrame a z) then 1 else -1
      let read (F : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
        (CovariantSobolev.tensorRank 2 k)) (v : IndexWord k) :=
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis F a v l z
      read (AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV k) (prependToPair k p i j) =
        chartPairProject (s * Real.sqrt B.det) B⁻¹ i j
          (fun x y => read (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k)
            (prependToPair k p x y)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D T V hT hV hP k
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  classical
  induction k with
  | zero =>
    intro a z hz p i j l c B s read
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero, AdjointHigherCovariantJets.smoothJetTensor_zero]
    let L : ASDAdjoint.Fiber E (c.symm z) →L[ℝ] ℝ :=
      (b.coord l).toContinuousLinearMap.comp
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ (c.symm z))
    have h := chartPairProject_native_read g a z hz.1 (T (c.symm z)) L i j
    rw [← hP (c.symm z)] at h
    have hrep (U : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2) (x y : Fin 4) :
        read U (prependToPair 0 p x y) = L (U (c.symm z) ![chartFrame a z x,chartFrame a z y]) := by
      unfold read CovariantWeakSobolev.tensorCoefficient L
      rw [ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hz.2]
      have htuple : (fun t : Fin 2 => chartFrame a z (prependToPair 0 p x y t)) =
          ![chartFrame a z x, chartFrame a z y] := by
        funext t
        fin_cases t <;> rfl
      let H (v : Fin 2 → TangentSpace (𝓡 4) (c.symm z)) :=
        b.repr ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
          ⟨c.symm z, U (c.symm z) v⟩).2) l
      change H (fun t : Fin 2 => chartFrame a z (prependToPair 0 p x y t)) =
        H ![chartFrame a z x, chartFrame a z y]
      exact congrArg H htuple
    simp_rw [hrep]
    exact h
  | succ k ih =>
    intro a z hz p i j out c B s read
    let U₀ := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
    let V₀ := AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV k
    let hU₀ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
    let hV₀ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D V hV k
    let U (y : Model 4) (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :=
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b U₀ a (prependToPair k p i j) l y
    let W (y : Model 4) (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :=
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b V₀ a (prependToPair k p i j) l y
    let Γ : FourArray := fun l t => CovariantSobolev.christoffel g a z l (p 0) t
    let C := fun l : Fin r => CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel
      D.val b a (p 0) out l z
    let e := EuclideanSpace.basisFun (Fin 4) ℝ (p 0)
    let δU (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :=
      fderiv ℝ (fun y => U y p i j l) z e
    let δW (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :=
      fderiv ℝ (fun y => W y p i j l) z e
    let β := Fin.tail p
    let Gm := CovariantSobolev.chartMetric g a
    let ρ (y : Model 4) := s * Real.sqrt (Gm y).det
    let L (i j : Fin 4) := chartPairProject (ρ z) B⁻¹ i j
    have hVal (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin r) :
        W z p i j l = L i j (fun x y => U z p x y l) := ih a z hz p i j l
    have hδ (i j : Fin 4) :
        δW β i j out =
          tailConnection Γ (fun x y => L x y (fun a b => U z β a b out)) i j +
            L i j (fun a b => δU β a b out - tailConnection Γ (fun x y => U z β x y out) a b) := by
      let path (t : ℝ) := z + t • e
      have hp : HasDerivAt path e 0 := by
        simpa only [path, one_smul, id_eq] using
          (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
      have hU_diff (i j : Fin 4) : DifferentiableAt ℝ (fun y => U y β i j out) z :=
        adjoint_tensorCoefficient_diff E J b U₀ hU₀ a z hz (prependToPair k β i j) out
      have hW_diff : DifferentiableAt ℝ (fun y => W y β i j out) z :=
        adjoint_tensorCoefficient_diff E J b V₀ hV₀ a z hz (prependToPair k β i j) out
      have hW_deriv : HasDerivAt (fun t : ℝ => W (path t) β i j out) (δW β i j out) 0 := by
        have hf : HasFDerivAt (fun y => W y β i j out)
            (fderiv ℝ (fun y => W y β i j out) z) (path 0) := by
          simpa [path] using hW_diff.hasFDerivAt
        exact hf.comp_hasDerivAt 0 hp
      have h_eq : (fun y => W y β i j out) =ᶠ[𝓝 z]
          (fun y => chartPairProject (ρ y) (Gm y)⁻¹ i j (fun x v => U y β x v out)) := by
        filter_upwards [(adjoint_chartDomain_isOpen E J a).mem_nhds hz,
          chartOrientation_sign_eventually G a z hz.1] with y hy hs
        have h := ih a y hy β i j out
        change W y β i j out = chartPairProject
          ((if 0 < ASDGeometry.orientationForm G (c.symm y) (chartFrame a y) then (1:ℝ) else -1) *
            Real.sqrt (Gm y).det) (Gm y)⁻¹ i j (fun x v => U y β x v out) at h
        rw [hs] at h
        exact h
      have h_eq_path : (fun t : ℝ => W (path t) β i j out) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => chartPairProject (ρ (path t)) (Gm (path t))⁻¹ i j
            (fun x y => U (path t) β x y out)) := by
        apply Filter.EventuallyEq.comp_tendsto h_eq
        simpa [path] using hp.continuousAt.tendsto
      have hcalc := chartPairProject_line_rule g a z hz.1 (p 0) s
        (fun y x v => U y β x v out) hU_diff i j
      exact hW_deriv.unique (hcalc.congr_of_eventuallyEq h_eq_path)
    have hCore := raw_covariant_tail_commutation C Γ (ρ z) B⁻¹ (U z) δU δW out β i j hδ
    have hsV := adjoint_firstTensor_coefficient E J g A D b V₀ hV₀ a z hz (p 0)
      (prependToPair k β i j) out
    have hsU (a' b' : Fin 4) := adjoint_firstTensor_coefficient E J g A D b U₀ hU₀ a z hz (p 0)
      (prependToPair k β a' b') out
    have hTuple (a' b' : Fin 4) : prependToPair (k+1) p a' b' =
        Fin.cons (p 0) (prependToPair k β a' b') :=
      congrArg (fun t => prependToPair (k+1) t a' b') (Fin.cons_self_tail p).symm |>.trans
        (cons_prependToPair k (p 0) β a' b')
    have hVC := firstPair_prefix_sum Γ k
      (fun v => CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b V₀ a v out z) β i j
    have hUC (a' b' : Fin 4) := firstPair_prefix_sum Γ k
      (fun v => CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b U₀ a v out z) β a' b'
    simp only [smul_eq_mul] at hVC hUC
    rw [← hTuple] at hsV
    simp_rw [← hTuple] at hsU
    change read (AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV (k+1))
        (prependToPair (k+1) p i j) =
      L i j (fun a' b' => read (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (k+1))
        (prependToPair (k+1) p a' b'))
    unfold read
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ, AdjointHigherCovariantJets.smoothJetTensor_succ]
    change _ = L i j (fun a' b' =>
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
        (AdjointFirstCovariantTensor.firstTensor E J g D.val U₀ hU₀) a
          (prependToPair (k+1) p a' b') out z)
    rw [hsV, hVC]
    have hRows (a' b' : Fin 4) :
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
          (AdjointFirstCovariantTensor.firstTensor E J g D.val U₀ hU₀) a
          (prependToPair (k+1) p a' b') out z =
        δU β a' b' out + (∑ c, C c * U z β a' b' c) -
          ((∑ t : Fin k, ∑ w : Fin 4, Γ w (β t) * U z (Function.update β t w) a' b' out) +
            tailConnection Γ (fun x y => U z β x y out) a' b') := by
      exact (hsU a' b').trans (by rw [hUC a' b'])
    rw [show (fun a' b' => CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
        (AdjointFirstCovariantTensor.firstTensor E J g D.val U₀ hU₀) a
        (prependToPair (k+1) p a' b') out z) = _ from funext fun a' => funext (hRows a')]
    change δW β i j out + _ - _ = _
    simp_rw [show ∀ β' i' j' l', CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel
      b V₀ a (prependToPair k β' i' j') l' z = L i' j' (fun x y => U z β' x y l') from hVal]
    simp only [tailConnection] at hCore ⊢
    exact hCore

end ActualCovariantHodgeJets

section WholeJetReadout

set_option linter.style.haveILetI false
open Module CovariantSobolev

private theorem prependToPair_surj {X : Type*} (k : ℕ)
    (u : Fin (CovariantSobolev.tensorRank 2 k) → X) :
    ∃ (p : Fin k → X) (i j : X), u = prependToPair k p i j := by
  induction k with
  | zero =>
    change Fin 2 → X at u
    exact ⟨Fin.elim0, u 0, u 1, (pair_vector u).symm⟩
  | succ k ih =>
    change Fin (CovariantSobolev.tensorRank 2 k + 1) → X at u
    obtain ⟨p,i,j,h⟩ := ih (Fin.tail u)
    exact ⟨Fin.cons (u 0) p, i,j,
      (Fin.cons_self_tail u).symm.trans
        ((congrArg (Fin.cons (u 0)) h).trans (cons_prependToPair k _ p i j).symm)⟩

private theorem map_prependToPair {X Y : Type*} (f : X → Y) (k : ℕ)
    (p : Fin k → X) (i j : X) :
    (fun t => f (prependToPair k p i j t)) = prependToPair k (fun t => f (p t)) (f i) (f j) := by
  induction k with
  | zero =>
    funext t
    change Fin 2 at t
    fin_cases t <;> rfl
  | succ k ih =>
    change (fun t => f (Fin.cons (n := CovariantSobolev.tensorRank 2 k) (α := fun _ => X) (p 0)
      (prependToPair k (Fin.tail p) i j) t)) =
      Fin.cons (n := CovariantSobolev.tensorRank 2 k) (α := fun _ => Y) (f (p 0))
        (prependToPair k (fun t => f (p t.succ)) (f i) (f j))
    funext t
    refine Fin.cases rfl (fun t => ?_) t
    exact congrFun (ih (Fin.tail p)) t

private theorem native_hodge_tail_jets
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T V : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V),
      (∀ q, V q = hodgeProjectionAt g q (T q)) →
    ∀ (k : ℕ) (q : ASDGeometry.Complement G),
      AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV k q =
        fiberTailProjection (hodgeProjectionAt g q) k
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D T V hT hV hP k q
  let c := extChartAt (𝓡 4) q
  let z := c q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hz : z ∈ c.target := c.map_source hq
  have hback : c.symm z = q := c.left_inv hq
  let q' := c.symm z
  suffices h : AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV k q' =
      fiberTailProjection (hodgeProjectionAt g q') k
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k q') by
    have hq' : q' = q := hback
    revert h
    rw [hq']
    exact id
  have hb : q' ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet := by
    rw [show q' = q from hback]
    exact mem_baseSet_trivializationAt _ _ _
  have hzD : z ∈ CovariantWeakSobolev.chartDomain ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) q := ⟨hz,hb⟩
  have hinv : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ,mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := q) hz
  obtain ⟨e,he⟩ := hinv
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
  have hB (i : Fin 4) : B i = chartFrame q z i := by
    change e (EuclideanSpace.basisFun (Fin 4) ℝ i) = chartFrame q z i
    let u : TangentSpace 𝓘(ℝ, Model 4) z := (NormedSpace.fromTangentSpace z).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ i)
    change e u = (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z) u
    exact DFunLike.congr_fun he u
  let U := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k q'
  let W := AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV k q'
  let b := ASDDomains.coefficientBasis
  let E₀ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let f := E₀.continuousLinearEquivAt ℝ q' hb
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => B)
  intro v
  obtain ⟨p,i,j,rfl⟩ := prependToPair_surj k v
  simp only [hB]
  rw [map_prependToPair (chartFrame q z)]
  let v := prependToPair k (fun t => chartFrame q z (p t)) (chartFrame q z i) (chartFrame q z j)
  change W v = fiberTailProjection (hodgeProjectionAt g q') k U v
  unfold v
  rw [fiberTailProjection_value]
  apply f.injective
  apply b.repr.injective
  ext l
  let L : ASDAdjoint.Fiber E q' →L[ℝ] ℝ := (b.coord l).toContinuousLinearMap.comp f.toContinuousLinearMap
  have hChart := original_jets_chart_hodge E J g A D T V hT hV hP k q z hzD p i j l
  have hModel := chartPairProject_native_read g q z hz
      (tensorSlice k U (fun t => chartFrame q z (p t))) L i j
  change L (W (prependToPair k (fun t => chartFrame q z (p t))
        (chartFrame q z i) (chartFrame q z j))) =
    L (hodgeProjectionAt g q' (tensorSlice k U (fun t => chartFrame q z (p t)))
      ![chartFrame q z i,chartFrame q z j])
  rw [hModel]
  have hCoef (F : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
        (CovariantSobolev.tensorRank 2 k)) (a b : Fin 4) :
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        F q (prependToPair k p a b) l z =
      L (F q' (prependToPair k (fun t => chartFrame q z (p t))
        (chartFrame q z a) (chartFrame q z b))) := by
    unfold CovariantWeakSobolev.tensorCoefficient L
    rw [← map_prependToPair (chartFrame q z)]
    rfl
  simp_rw [hCoef] at hChart
  simp only [tensorSlice_value]
  exact hChart

private theorem fiberTailProjection_CFC_rows
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (k : ℕ)
      (T : TangentSpace (𝓡 4) q [×CovariantSobolev.tensorRank 2 k]→L[ℝ] ASDAdjoint.Fiber E q)
      (p : Fin k → Fin 4) (i j : Fin 4) (l : Fin ASDDomains.coefficientDimension),
      let R := CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
      let t := (R T).ofLp
      let alt (i j : Fin 4) := (1/2 : ℝ) *
        (t (prependToPair k p i j,l) - t (prependToPair k p j i,l))
      let pair := dualOrderedPair (i,j)
      (R (fiberTailProjection (hodgeProjectionAt g q) k T)).ofLp (prependToPair k p i j,l) =
        (1/2 : ℝ) * (alt i j + metricOrientationSign G q * alt pair.1 pair.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g q k T p i j l R t alt pair
  let v := metricFrame g q
  let Q := fiberTailProjection (hodgeProjectionAt g q) k T
  let L : ASDAdjoint.Fiber E q →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj l).toLinearMap.comp
      (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis).toLinearMap
  let B := tensorSlice k T (fun j => v (p j))
  let A := alternateForm B
  let s := metricOrientationSign G q
  have hQ : Q (fun x => v (prependToPair k p i j x)) =
      (1/2 : ℝ) • (A ![v i,v j] + s • A ![v pair.1,v pair.2]) := by
    unfold Q
    rw [map_prependToPair v, fiberTailProjection_value, hodgeProjectionAt_value]
    change (1/2 : ℝ) • (A ![v i,v j] + ASDGeometry.hodgeAt G g q A ![v i,v j]) = _
    rw [metric_rows_hodge g q A i j]
  have hAlt (a b : Fin 4) : A ![v a,v b] = (1/2 : ℝ) •
      (T (fun t => v (prependToPair k p a b t)) - T (fun t => v (prependToPair k p b a t))) := by
    change alternateTensorCLM B ![v a,v b] = _
    rw [alternateTensor_value, swap_pair_value, tensorSlice_value, tensorSlice_value]
    simp only [map_prependToPair]
  have hRead (P : TangentSpace (𝓡 4) q [×CovariantSobolev.tensorRank 2 k]→L[ℝ] ASDAdjoint.Fiber E q)
      (a b : Fin 4) : (R P).ofLp (prependToPair k p a b,l) =
        L (P (fun x => v (prependToPair k p a b x))) := rfl
  have hA (a b : Fin 4) : L (A ![v a,v b]) = alt a b := by
    rw [hAlt, map_smul, map_sub, smul_eq_mul]
    exact congrArg ((1/2 : ℝ) * ·) (congrArg₂ (· - ·) (hRead T a b).symm (hRead T b a).symm)
  change (R Q).ofLp (prependToPair k p i j,l) = (1/2 : ℝ) * (alt i j + s * alt pair.1 pair.2)
  rw [hRead, hQ, map_smul, map_add, map_smul, hA, hA]
  rfl


end WholeJetReadout


private def literalAppendPair :
    ∀ k : ℕ, (Fin k → Fin 4) → Fin 4 → Fin 4 →
      Fin (CovariantSobolev.tensorRank 2 k) → Fin 4 :=
  Nat.rec (motive := fun k => (Fin k → Fin 4) → Fin 4 → Fin 4 →
    Fin (CovariantSobolev.tensorRank 2 k) → Fin 4)
    (fun _ i j => ![i,j])
    (fun _ step w i j => Fin.cons (w 0) (step (Fin.tail w) i j))

private theorem literalAppendPair_eq (k : ℕ) (w : Fin k → Fin 4) (i j : Fin 4) :
    literalAppendPair k w i j = prependToPair k w i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fin.cons (n := CovariantSobolev.tensorRank 2 k) (α := fun _ => Fin 4)
        (w 0) (literalAppendPair k (Fin.tail w) i j) = prependToPair (k+1) w i j
    rw [prependToPair, ih]

set_option linter.style.haveILetI false in
theorem the_same_original_covariant_jet_reads_the_actual_self_dual_projection :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E 2;
  let TForm := ASDClosedGraph.TwoForm E;
  let basis := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let metricSign (q : P) : ℝ :=
    if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then 1 else -1;
  let pair : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
    ![![(0,0), (2,3), (3,1), (1,2)],
      ![(3,2), (1,1), (0,3), (2,0)],
      ![(1,3), (3,0), (2,2), (0,1)],
      ![(2,1), (0,2), (1,0), (3,3)]];
  let appendPair : ∀ k : ℕ, (Fin k → Fin 4) → Fin 4 → Fin 4 →
      Fin (CovariantSobolev.tensorRank 2 k) → Fin 4 :=
    Nat.rec (motive := fun k => (Fin k → Fin 4) → Fin 4 → Fin 4 →
      Fin (CovariantSobolev.tensorRank 2 k) → Fin 4)
      (fun _ i j => ![i,j])
      (fun _ step w i j => Fin.cons (w 0) (step (Fin.tail w) i j));
  let read (F : Tensor) (k : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) F k;
  ∀ (T : Tensor) (F : TForm),
    CovariantSobolev.SmoothTensor ad T →
    (∀ (q : P) (X Y : Tan q), F q ![X,Y] = (1/2 : ℝ) • (T q ![X,Y] - T q ![Y,X])) →
    let V : Tensor := fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ad V →
    ∀ (k : ℕ) (q : P) (w : Fin k → Fin 4) (i j : Fin 4) (l : Fin r),
      let t := (read T k q).ofLp;
      let a := fun i j : Fin 4 => (1/2 : ℝ) *
        (t (appendPair k w i j,l) - t (appendPair k w j i,l));
      (read V k q).ofLp (appendPair k w i j,l) =
        (1/2 : ℝ) * (a i j + metricSign q * a (pair i j).1 (pair i j).2) := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro T F hT hAlt hV k q w i j l
  let V : ASDAdjoint.CovariantTensor E 2 :=
    fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
  have hF (x : P) : alternateForm (T x) = F x := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [← pair_vector v]
    change alternateTensorCLM (T x) ![v 0,v 1] = _
    rw [alternateTensor_value, swap_pair_value]
    exact (hAlt x (v 0) (v 1)).symm
  have hSame (x : P) : V x = hodgeProjectionAt g x (T x) := by
    rw [hodgeProjectionAt_value, hF x]
    rfl
  let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
  let Vj := AdjointHigherCovariantJets.smoothJetTensor E J g A D V hV k
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := CovariantSobolev.tensorRank 2 k) ASDAdjoint.AdjointModel g q b
  let read (U : ASDAdjoint.CovariantTensor E 2) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) U k q
  have hJT : read T = R (Tj q) := by
    simpa only [read, R, one_smul] using
      (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q (Tj q)
        (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT k q).symm)
  have hJV : read V = R (Vj q) := by
    simpa only [read, R, one_smul] using
      (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ASDAdjoint.AdjointModel g D.val b (fun _ => 1) V k q (Vj q)
        (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D V hV k q).symm)
  have hJet : Vj q = fiberTailProjection (hodgeProjectionAt g q) k (Tj q) :=
    native_hodge_tail_jets E J g A D T V hT hV hSame k q
  let t (a b : Fin 4) := (read T).ofLp (literalAppendPair k w a b,l)
  let alt (a b : Fin 4) := (1/2 : ℝ) * (t a b - t b a)
  let pair := dualOrderedPair (i,j)
  change (read V).ofLp (literalAppendPair k w i j,l) =
    (1/2 : ℝ) * (alt i j + metricOrientationSign G q * alt pair.1 pair.2)
  unfold alt t
  simp only [literalAppendPair_eq]
  rw [hJV, hJT, hJet]
  exact fiberTailProjection_CFC_rows E J g q k (Tj q) w i j l

end KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
