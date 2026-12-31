import KnotHolonomy.FullContracts20261013.FloerPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
namespace KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

open scoped _root_.Topology InnerProductSpace BigOperators

open private quaternion readQuaternion vector_norm_sq quaternion_mem_su2 original_su2_read_inverse
  quaternionLinear quaternion_smooth_and_deriv from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

private abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

private def rowEnergy (M : Matrix2) : ℝ :=
  Complex.normSq (M 0 0) + Complex.normSq (M 0 1)

private def rowMatrix (M : Matrix2) : Matrix2 :=
  !![M 0 0, M 0 1; -star (M 0 1), star (M 0 0)]

private def rowReadLinear : Matrix2 →ₗ[ℝ] Coordinates where
  toFun := readQuaternion
  map_add' M N := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [readQuaternion]
  map_smul' r M := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [readQuaternion, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private theorem rowRead_smooth : ContDiff ℝ ∞ (readQuaternion : Matrix2 → Coordinates) :=
  rowReadLinear.toContinuousLinearMap.contDiff

private theorem read_norm_sq (M : Matrix2) : ‖readQuaternion M‖ ^ 2 = rowEnergy M := by
  rw [vector_norm_sq]
  simp [rowEnergy, readQuaternion, Complex.normSq_apply]
  ring

private theorem rowEnergy_smooth : ContDiff ℝ ∞ rowEnergy := by
  have hs (i : Fin 4) : ContDiff ℝ ∞ (fun M : Matrix2 => (readQuaternion M i) ^ 2) :=
    ((contDiff_piLp_apply 2 (i := i)).comp rowRead_smooth).pow 2
  have heq : rowEnergy = fun M : Matrix2 =>
      (readQuaternion M 0) ^ 2 + (readQuaternion M 1) ^ 2 +
      (readQuaternion M 2) ^ 2 + (readQuaternion M 3) ^ 2 := by
    funext M
    rw [← read_norm_sq, vector_norm_sq]
  rw [heq]
  exact (((hs 0).add (hs 1)).add (hs 2)).add (hs 3)

private theorem quaternion_read_eq (M : Matrix2) : quaternion (readQuaternion M) = rowMatrix M := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternion, readQuaternion, rowMatrix, Complex.mul_re, Complex.mul_im]

private def normalizedRow (M : Matrix2) : Coordinates :=
  (Real.sqrt (rowEnergy M))⁻¹ • readQuaternion M

private theorem normalizedRow_norm (M : Matrix2) (h : 0 < rowEnergy M) :
    ‖normalizedRow M‖ = 1 := by
  have hsqrt : Real.sqrt (rowEnergy M) = ‖readQuaternion M‖ := by
    rw [← read_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hread : ‖readQuaternion M‖ ≠ 0 := by
    rw [← hsqrt]
    exact (Real.sqrt_pos.2 h).ne'
  rw [normalizedRow, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    hsqrt, inv_mul_cancel₀ hread]

private theorem normalizedRow_smoothAt (M : Matrix2) (h : 0 < rowEnergy M) :
    ContDiffAt ℝ ∞ normalizedRow M := by
  have hSqrt : ContDiffAt ℝ ∞ (fun X => Real.sqrt (rowEnergy X)) M :=
    rowEnergy_smooth.contDiffAt.sqrt h.ne'
  exact (hSqrt.inv (Real.sqrt_pos.2 h).ne').smul rowRead_smooth.contDiffAt

private def rowUnit (M : Matrix2) : SU2 :=
  if h : 0 < rowEnergy M then
    ⟨quaternion (normalizedRow M), quaternion_mem_su2 _ (normalizedRow_norm M h)⟩
  else 1

private theorem rowUnit_coe_of_pos (M : Matrix2) (h : 0 < rowEnergy M) :
    (rowUnit M : Matrix2) = quaternion (normalizedRow M) := by
  rw [rowUnit, dite_eq_left h]

private theorem rowUnit_coe_formula (M : Matrix2) (h : 0 < rowEnergy M) :
    (rowUnit M : Matrix2) = (Real.sqrt (rowEnergy M))⁻¹ • rowMatrix M := by
  rw [rowUnit_coe_of_pos M h, normalizedRow]
  calc
    quaternion ((Real.sqrt (rowEnergy M))⁻¹ • readQuaternion M) =
        (Real.sqrt (rowEnergy M))⁻¹ • quaternion (readQuaternion M) :=
      quaternionLinear.map_smul _ _
    _ = _ := by rw [quaternion_read_eq]

private theorem rowEnergy_unit (U : SU2) : rowEnergy (U : Matrix2) = 1 := by
  rw [← read_norm_sq, (original_su2_read_inverse (U : Matrix2) U.property).1]
  norm_num

private theorem rowUnit_unit (U : SU2) : rowUnit (U : Matrix2) = U := by
  apply Subtype.ext
  rw [rowUnit_coe_of_pos _ (by rw [rowEnergy_unit]; norm_num), normalizedRow,
    rowEnergy_unit, Real.sqrt_one, inv_one, one_smul]
  exact (original_su2_read_inverse (U : Matrix2) U.property).2


private def squaredRadius (t : Fin 3 → ℝ) : ℝ :=
  t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2

private theorem squaredRadius_nonneg (t : Fin 3 → ℝ) : 0 ≤ squaredRadius t := by
  unfold squaredRadius
  positivity

private def inverseStereographic (e : ℝ) (t : Fin 3 → ℝ) : Coordinates :=
  WithLp.toLp 2 (Fin.cases (e * (squaredRadius t - 1) / (squaredRadius t + 1))
    (fun i : Fin 3 => 2 * t i / (squaredRadius t + 1)))

private theorem inverseStereographic_zero (e : ℝ) (t : Fin 3 → ℝ) :
    inverseStereographic e t 0 = e * (squaredRadius t - 1) / (squaredRadius t + 1) := rfl

private theorem inverseStereographic_succ (e : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) :
    inverseStereographic e t i.succ = 2 * t i / (squaredRadius t + 1) := rfl

private theorem inverseStereographic_norm (e : ℝ) (he : e ^ 2 = 1) (t : Fin 3 → ℝ) :
    ‖inverseStereographic e t‖ = 1 := by
  have hd : squaredRadius t + 1 ≠ 0 := by linarith [squaredRadius_nonneg t]
  have hs : ‖inverseStereographic e t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [inverseStereographic_zero, inverseStereographic_succ, div_pow, mul_pow, he, one_mul]
    field_simp [hd]
    unfold squaredRadius
    ring
  nlinarith [norm_nonneg (inverseStereographic e t)]

private theorem inverseStereographic_smooth (e : ℝ) :
    ContDiff ℝ ∞ (inverseStereographic e) := by
  have hs : ContDiff ℝ ∞ squaredRadius := by
    unfold squaredRadius
    exact (((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)
  have hd (t : Fin 3 → ℝ) : squaredRadius t + 1 ≠ 0 := by linarith [squaredRadius_nonneg t]
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [inverseStereographic_zero]
    exact (contDiff_const.mul (hs.sub contDiff_const)).div (hs.add contDiff_const) hd
  · simp only [inverseStereographic_succ]
    exact (contDiff_const.mul (contDiff_apply ℝ ℝ j)).div (hs.add contDiff_const) hd

private def stereographicRead (e : ℝ) (v : Coordinates) (i : Fin 3) : ℝ :=
  v i.succ / (1 - e * v 0)

private theorem inverseStereographic_read (e : ℝ) (he : e ^ 2 = 1) (v : Coordinates)
    (hv : ‖v‖ = 1) (hd : 1 - e * v 0 ≠ 0) :
    inverseStereographic e (stereographicRead e v) = v := by
  let x := v 0
  let d := 1 - e * x
  have hd' : d ≠ 0 := hd
  have hsum : squaredRadius (fun j => v j.succ) = 1 - x ^ 2 := by
    have hn := vector_norm_sq v
    rw [hv, one_pow] at hn
    change v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 - (v 0) ^ 2
    linarith
  have hprod : (1 + e * x) * d = 1 - x ^ 2 := by
    calc
      _ = 1 - e ^ 2 * x ^ 2 := by dsimp [d]; ring
      _ = _ := by rw [he, one_mul]
  have hratio : squaredRadius (stereographicRead e v) = (1 + e * x) / d := by
    calc
      _ = squaredRadius (fun j => v j.succ) / d ^ 2 := by
        simp only [squaredRadius, stereographicRead, div_pow, add_div, d, x]
      _ = _ := by
        rw [hsum, ← hprod, pow_two, mul_div_mul_right _ _ hd']
  have hplus : squaredRadius (stereographicRead e v) + 1 = 2 / d := by
    rw [hratio]
    field_simp [hd']
    dsimp [d]
    ring
  have hminus : squaredRadius (stereographicRead e v) - 1 = (2 * e * x) / d := by
    rw [hratio]
    field_simp [hd']
    dsimp [d]
    ring
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change inverseStereographic e (stereographicRead e v) 0 = x
    rw [inverseStereographic_zero, hplus, hminus]
    calc
      _ = e ^ 2 * x := by field_simp [hd']
      _ = _ := by rw [he, one_mul]
  · change inverseStereographic e (stereographicRead e v) j.succ = v j.succ
    rw [inverseStereographic_succ, hplus]
    change (2 * (v j.succ / d)) / (2 / d) = v j.succ
    field_simp [hd']

private def tupleCoordinates (r : ℕ) :
    (Fin r → Fin 3 → ℝ) ≃ₗ[ℝ] (Fin (3 * r) → ℝ) where
  toFun a k := a (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  invFun a i j := a (finProdFinEquiv (j, i))
  left_inv a := by ext i j; simp
  right_inv a := by
    funext i
    change a (finProdFinEquiv (finProdFinEquiv.symm i)) = a i
    rw [Equiv.apply_symm_apply]
  map_add' x y := rfl
  map_smul' c x := rfl

private def stereographicPlot {r : ℕ} (e : Fin r → ℝ) (he : ∀ i, (e i) ^ 2 = 1)
    (t : Fin (3 * r) → ℝ) (i : Fin r) : SU2 :=
  ⟨quaternion (inverseStereographic (e i) ((tupleCoordinates r).symm t i)),
    quaternion_mem_su2 _ (inverseStereographic_norm (e i) (he i) _)⟩

private theorem stereographicPlot_smooth {r : ℕ} (e : Fin r → ℝ) (he : ∀ i, (e i) ^ 2 = 1) :
    ContDiff ℝ ∞ (fun t => fun i => (stereographicPlot e he t i : Matrix2)) := by
  apply contDiff_pi.mpr
  intro i
  exact quaternion_smooth_and_deriv.1.comp
    ((inverseStereographic_smooth (e i)).comp
      ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp (tupleCoordinates r).symm.toContinuousLinearEquiv.contDiff))


private theorem normalizedClass_smoothAt {r : ℕ} {f : (Fin r → SU2) → ℝ}
    (hPlot : PlotSmoothClassFunction r f) (M : Fin r → Matrix2)
    (hRows : ∀ i, 0 < rowEnergy (M i)) :
    ContDiffAt ℝ ∞ (fun W : Fin r → Matrix2 => f (fun i => rowUnit (W i))) M := by
  let e (i : Fin r) : ℝ := if normalizedRow (M i) 0 = 1 then -1 else 1
  have he (i : Fin r) : (e i) ^ 2 = 1 := by
    dsimp [e]
    split <;> norm_num
  let denominator (i : Fin r) (W : Fin r → Matrix2) := 1 - e i * normalizedRow (W i) 0
  have hDen (i : Fin r) : denominator i M ≠ 0 := by
    dsimp [denominator, e]
    split
    · rename_i h
      norm_num [h]
    · rename_i h
      intro hz
      apply h
      linarith
  have hRow (i : Fin r) :
      ContDiffAt ℝ ∞ (fun W : Fin r → Matrix2 => normalizedRow (W i)) M :=
    ContDiffAt.fun_comp (f := fun W : Fin r → Matrix2 => W i) (g := normalizedRow) M
      (normalizedRow_smoothAt (M i) (hRows i)) (contDiffAt_apply ℝ Matrix2 i M)
  have hCoordinate (i : Fin r) (j : Fin 4) :
      ContDiffAt ℝ ∞ (fun W : Fin r → Matrix2 => normalizedRow (W i) j) M :=
    (contDiff_piLp_apply 2 (i := j)).contDiffAt.comp M (hRow i)
  have hDenSmooth (i : Fin r) : ContDiffAt ℝ ∞ (denominator i) M :=
    contDiffAt_const.sub (contDiffAt_const.mul (hCoordinate i 0))
  let chart (W : Fin r → Matrix2) (i : Fin r) : Fin 3 → ℝ :=
    stereographicRead (e i) (normalizedRow (W i))
  have hChart : ContDiffAt ℝ ∞ chart M := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact (hCoordinate i j.succ).div (hDenSmooth i) (hDen i)
  let coefficients (W : Fin r → Matrix2) := tupleCoordinates r (chart W)
  have hCoefficients : ContDiffAt ℝ ∞ coefficients M :=
    (tupleCoordinates r).toContinuousLinearEquiv.contDiff.contDiffAt.comp M hChart
  have hGlobal : ContDiff ℝ ∞ (fun t => f (stereographicPlot e he t)) :=
    hPlot (3 * r) (stereographicPlot e he) (stereographicPlot_smooth e he)
  have hSmooth : ContDiffAt ℝ ∞ (fun W : Fin r → Matrix2 =>
      f (stereographicPlot e he (coefficients W))) M :=
    hGlobal.contDiffAt.comp M hCoefficients
  have hRowsNear : ∀ᶠ W in 𝓝 M, ∀ i, 0 < rowEnergy (W i) := by
    apply Filter.eventually_all.2
    intro i
    exact continuousAt_const.eventually_lt
      ((rowEnergy_smooth.comp (contDiff_apply ℝ Matrix2 i)).continuous.continuousAt) (hRows i)
  have hDenNear : ∀ᶠ W in 𝓝 M, ∀ i, denominator i W ≠ 0 := by
    apply Filter.eventually_all.2
    intro i
    exact (hDenSmooth i).continuousAt.eventually_ne (hDen i)
  apply hSmooth.congr_of_eventuallyEq
  filter_upwards [hRowsNear, hDenNear] with W hW hDW
  apply congrArg f
  funext i
  apply Subtype.ext
  change (rowUnit (W i) : Matrix2) =
    quaternion (inverseStereographic (e i) ((tupleCoordinates r).symm (tupleCoordinates r (chart W)) i))
  rw [rowUnit_coe_of_pos (W i) (hW i), LinearEquiv.symm_apply_apply]
  exact congrArg quaternion (inverseStereographic_read (e i) (he i) (normalizedRow (W i))
    (normalizedRow_norm _ (hW i)) (hDW i)).symm

private def rowCutoff (M : Matrix2) : ℝ :=
  Real.smoothTransition (4 * rowEnergy M - 1)

private theorem rowCutoff_smooth : ContDiff ℝ ∞ rowCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul rowEnergy_smooth).sub contDiff_const)

private theorem rowCutoff_zero (M : Matrix2) (h : rowEnergy M ≤ 1 / 4) : rowCutoff M = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem rowCutoff_one (M : Matrix2) (h : 1 / 2 ≤ rowEnergy M) : rowCutoff M = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def ambientEvaluation {r : ℕ} (f : (Fin r → SU2) → ℝ) (M : Fin r → Matrix2) : ℝ :=
  (∏ i, rowCutoff (M i)) * f (fun i => rowUnit (M i))

private theorem ambientEvaluation_zero {r : ℕ} (f : (Fin r → SU2) → ℝ) (M : Fin r → Matrix2)
    (h : ∃ i : Fin r, rowEnergy (M i) ≤ 1 / 4) : ambientEvaluation f M = 0 := by
  obtain ⟨i, hi⟩ := h
  have hProduct : (∏ j, rowCutoff (M j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (rowCutoff_zero _ hi)
  simp only [ambientEvaluation, hProduct, zero_mul]

private theorem ambientEvaluation_smooth {r : ℕ} {f : (Fin r → SU2) → ℝ}
    (hPlot : PlotSmoothClassFunction r f) : ContDiff ℝ ∞ (ambientEvaluation f) := by
  rw [contDiff_iff_contDiffAt]
  intro M
  by_cases h : ∀ i : Fin r, 0 < rowEnergy (M i)
  · have hCutoff : ContDiff ℝ ∞ (fun W : Fin r → Matrix2 => ∏ i, rowCutoff (W i)) :=
      contDiff_prod fun i _ => rowCutoff_smooth.comp (contDiff_apply ℝ Matrix2 i)
    exact hCutoff.contDiffAt.mul (normalizedClass_smoothAt hPlot M h)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hSmall : rowEnergy (M i) < 1 / 4 := by linarith [le_of_not_gt hi]
    have hNear : ∀ᶠ W in 𝓝 M, rowEnergy (W i) < 1 / 4 :=
      ((rowEnergy_smooth.comp (contDiff_apply ℝ Matrix2 i)).continuous.continuousAt).eventually_lt
        continuousAt_const hSmall
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hNear] with W hW
    exact ambientEvaluation_zero f W ⟨i, hW.le⟩

private theorem ambientEvaluation_unit {r : ℕ} (f : (Fin r → SU2) → ℝ) (U : Fin r → SU2) :
    ambientEvaluation f (fun i => (U i : Matrix2)) = f U := by
  have hCutoff (i : Fin r) : rowCutoff (U i : Matrix2) = 1 :=
    rowCutoff_one _ (by rw [rowEnergy_unit]; norm_num)
  have hProduct : (∏ i, rowCutoff (U i : Matrix2)) = 1 := Finset.prod_eq_one fun i _ => hCutoff i
  have hUnit : (fun i => rowUnit (U i : Matrix2)) = U := funext fun i => rowUnit_unit (U i)
  simp only [ambientEvaluation, hProduct, hUnit, one_mul]


theorem the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization :
∀ (r : ℕ) (f : (Fin r → SU2) → ℝ),
    let R := fun M : Matrix2 => Complex.normSq (M 0 0) + Complex.normSq (M 0 1)
    let Q := fun M : Matrix2 => !![M 0 0, M 0 1; -star (M 0 1), star (M 0 0)]
    (PlotSmoothClassFunction r f ∧ IntrinsicDiagonalInvariant r f) ↔
      ∃ F : AmbientClassFunction r,
        (∀ U : Fin r → SU2, F.scalar (fun i => (U i : Matrix2)) = f U) ∧
        (∀ M : Fin r → Matrix2, (∃ i : Fin r, R (M i) ≤ 1 / 4) → F.scalar M = 0) ∧
        ∀ M : Fin r → Matrix2, (∀ i : Fin r, 1 / 2 ≤ R (M i)) →
          ∃ U : Fin r → SU2,
            (∀ i : Fin r, (U i : Matrix2) = ((Real.sqrt (R (M i)))⁻¹ : ℝ) • Q (M i)) ∧
            F.scalar M = f U := by
  intro r f
  dsimp only
  constructor
  · rintro ⟨hPlot, hInvariant⟩
    let F : AmbientClassFunction r :=
      { scalar := ambientEvaluation f
        smooth := ambientEvaluation_smooth hPlot
        diagonal_invariant := by
          intro g U
          calc
            _ = f (fun i => g * U i * g⁻¹) := ambientEvaluation_unit f _
            _ = f U := hInvariant g U
            _ = _ := (ambientEvaluation_unit f U).symm }
    refine ⟨F, ambientEvaluation_unit f, ambientEvaluation_zero f, ?_⟩
    intro M hRows
    let U : Fin r → SU2 := fun i => rowUnit (M i)
    refine ⟨U, ?_, ?_⟩
    · intro i
      have h : 0 < rowEnergy (M i) := lt_of_lt_of_le (by norm_num) (hRows i)
      exact rowUnit_coe_formula (M i) h
    · have hProduct : (∏ i, rowCutoff (M i)) = 1 :=
        Finset.prod_eq_one fun i _ => rowCutoff_one _ (hRows i)
      change ambientEvaluation f M = f U
      simp only [ambientEvaluation, hProduct, one_mul, U]
  · rintro ⟨F, hReads, _, _⟩
    constructor
    · intro n p hp
      have h := F.smooth.comp hp
      have heq : (fun x => F.scalar (fun i => (p x i : Matrix2))) = fun x => f (p x) :=
        funext fun x => hReads (p x)
      change ContDiff ℝ ∞ (fun x => F.scalar (fun i => (p x i : Matrix2))) at h
      rw [heq] at h
      exact h
    · intro g U
      calc
        f (fun i => g * U i * g⁻¹) = F.scalar (fun i => ((g * U i * g⁻¹ : SU2) : Matrix2)) :=
          (hReads _).symm
        _ = F.scalar (fun i => (U i : Matrix2)) := F.diagonal_invariant g U
        _ = f U := hReads U


#print axioms the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization

end KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
