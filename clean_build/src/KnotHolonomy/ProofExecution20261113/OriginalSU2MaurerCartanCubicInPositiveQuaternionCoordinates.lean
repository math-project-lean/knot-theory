import KnotHolonomy.ProofExecution20261113.OriginalFirstLineCurvatureIsTheCurlOfItsDiskConnection
import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

private abbrev Q4 := EuclideanSpace ℝ (Fin 4)
private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B791:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ebe8b1d7c47d_B791_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def quaternion (x : Q4) : QMat :=
  !![(x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
    -(x 2 : ℂ) + (x 3 : ℂ) * Complex.I, (x 0 : ℂ) - (x 1 : ℂ) * Complex.I]

private def readQuaternion (g : QMat) : Q4 :=
  !₂[(g 0 0).re, (g 0 0).im, (g 0 1).re, (g 0 1).im]

private def firstAxis : Q4 := !₂[1,0,0,0]

private def orientedColumns (x v w z : Q4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (![x,v,w,z] j) i

private def imaginaryColumns (v w z : Q4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (![v,w,z] j) i.succ

private def alternatingCube (A B C : QMat) : QMat :=
  A * B * C + B * C * A + C * A * B - A * C * B - C * B * A - B * A * C

/-- The real coordinate matrix of left multiplication by the conjugate quaternion. -/
private def leftConjugate (x : Q4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x 0, x 1, x 2, x 3;
    -x 1, x 0, x 3, -x 2;
    -x 2, -x 3, x 0, x 1;
    -x 3, x 2, -x 1, x 0]

private def leftApply (x v : Q4) : Q4 :=
  WithLp.toLp 2 ((leftConjugate x).mulVec v.ofLp)

private theorem vector_norm_sq (x : Q4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

private theorem read_quaternion (x : Q4) : readQuaternion (quaternion x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [readQuaternion, quaternion, Complex.mul_re, Complex.mul_im]

private theorem quaternion_det (x : Q4) : (quaternion x).det = (‖x‖ ^ 2 : ℝ) := by
  rw [vector_norm_sq]
  apply Complex.ext <;>
    simp [quaternion, Matrix.det_fin_two, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem quaternion_first_axis : quaternion firstAxis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quaternion, firstAxis, Matrix.one_apply]

private def quaternionLinear : Q4 →ₗ[ℝ] QMat where
  toFun := quaternion
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quaternion, Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quaternion, Complex.mul_re, Complex.mul_im, Complex.real_smul]

private theorem quaternion_smooth_and_deriv :
    ContDiff ℝ ∞ quaternion ∧ ∀ x v : Q4, fderiv ℝ quaternion x v = quaternion v := by
  refine ⟨quaternionLinear.toContinuousLinearMap.contDiff, ?_⟩
  intro x v
  change fderiv ℝ (quaternionLinear.toContinuousLinearMap : Q4 → QMat) x v = quaternion v
  rw [ContinuousLinearMap.fderiv]
  rfl

run_cmd recordBoundary "LITERAL_QUATERNION_LINEAR_COORDINATES"

private theorem conjugate_product (x v : Q4) :
    (quaternion x).conjTranspose * quaternion v = quaternion (leftApply x v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternion, leftApply, leftConjugate, Matrix.conjTranspose_apply, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem left_apply_self (x : Q4) : leftApply x x = !₂[‖x‖ ^ 2,0,0,0] := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;>
    simp [leftApply, leftConjugate, dotProduct, Fin.sum_univ_four, vector_norm_sq] <;> ring

private theorem quaternion_mem_su2 (x : Q4) (hx : ‖x‖ = 1) :
    quaternion x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · change (quaternion x).conjTranspose * quaternion x = 1
    have hAxis : leftApply x x = firstAxis := by
      rw [left_apply_self, hx]
      norm_num [firstAxis]
    rw [conjugate_product, hAxis, quaternion_first_axis]
  · simpa [hx] using quaternion_det x

private theorem original_su2_read_inverse (g : QMat) (hg : g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖readQuaternion g‖ = 1 ∧ quaternion (readQuaternion g) = g := by
  obtain ⟨hu, hDet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hg
  have hLeft : g.conjTranspose * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
  have hAdj : g.conjTranspose = g.adjugate := by
    calc
      g.conjTranspose = g.conjTranspose * (g * g.adjugate) := by
        rw [Matrix.mul_adjugate, hDet, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, hLeft, one_mul]
  have h11 : g 1 1 = star (g 0 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using
      (congrArg (fun M : QMat => M 0 0) hAdj).symm
  have h10 : g 1 0 = -star (g 0 1) := by
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using
      congrArg Neg.neg (congrArg (fun M : QMat => M 1 0) hAdj).symm
  have hRead : quaternion (readQuaternion g) = g := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quaternion, readQuaternion, h10, h11, Complex.mul_re, Complex.mul_im]
  have hNorm : ((‖readQuaternion g‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← quaternion_det, hRead, hDet]
  have hNormR : ‖readQuaternion g‖ ^ 2 = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hNorm
  exact ⟨by nlinarith [norm_nonneg (readQuaternion g)], hRead⟩

run_cmd recordBoundary "ACTUAL_SU2_AND_INVERSE_READ"

private theorem left_conjugate_det (x : Q4) : (leftConjugate x).det = (‖x‖ ^ 2)^2 := by
  let M := leftConjugate x
  have h0 : M.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![x 0, x 3, -x 2; -x 3, x 0, x 1; x 2, -x 1, x 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![-x 1, x 3, -x 2; -x 2, x 0, x 1; -x 3, -x 1, x 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (2 : Fin 4).succAbove =
      !![-x 1, x 0, -x 2; -x 2, -x 3, x 1; -x 3, x 2, x 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : M.submatrix Fin.succ (3 : Fin 4).succAbove =
      !![-x 1, x 0, x 3; -x 2, -x 3, x 0; -x 3, x 2, -x 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num [M, leftConjugate, Matrix.det_fin_three, vector_norm_sq]
  ring

private theorem left_apply_columns (x a b c d : Q4) :
    orientedColumns (leftApply x a) (leftApply x b) (leftApply x c) (leftApply x d) =
      leftConjugate x * orientedColumns a b c d := by
  ext i j
  fin_cases j <;> rfl

private theorem imaginary_columns_det (v w z : Q4) :
    (orientedColumns firstAxis v w z).det = (imaginaryColumns v w z).det := by
  have hMinor : (orientedColumns firstAxis v w z).submatrix (0 : Fin 4).succAbove Fin.succ =
      imaginaryColumns v w z := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four, hMinor]
  simp [orientedColumns, firstAxis]

private theorem imaginary_orientation (x v w z : Q4) (hx : ‖x‖ = 1) :
    (imaginaryColumns (leftApply x v) (leftApply x w) (leftApply x z)).det =
      (orientedColumns x v w z).det := by
  have hAxis : leftApply x x = firstAxis := by
    rw [left_apply_self, hx]
    norm_num [firstAxis]
  rw [← imaginary_columns_det, ← hAxis, left_apply_columns, Matrix.det_mul, left_conjugate_det, hx]
  norm_num

run_cmd recordBoundary "CONJUGATE_LEFT_ACTION_PRESERVES_POSITIVE_UNIT_ORIENTATION"

private theorem quaternion_trace_cube (v w z : Q4) :
    Matrix.trace (alternatingCube (quaternion v) (quaternion w) (quaternion z)) =
      (-12 : ℂ) * ((imaginaryColumns v w z).det : ℂ) := by
  apply Complex.ext <;>
    simp [alternatingCube, quaternion, imaginaryColumns, Matrix.det_fin_three, Matrix.trace,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

run_cmd recordBoundary "SIX_TERM_ALTERNATING_TRACE"

theorem the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let I := Complex.I;
let Q := fun x : E4 => (!![
  (x 0 : ℂ) + (x 1 : ℂ) * I, (x 2 : ℂ) + (x 3 : ℂ) * I;
  -(x 2 : ℂ) + (x 3 : ℂ) * I, (x 0 : ℂ) - (x 1 : ℂ) * I] : K);
let readQ := fun g : K => (!₂[(g 0 0).re,(g 0 0).im,(g 0 1).re,(g 0 1).im] : E4);
let θ := fun (x v : E4) => (Q x).conjTranspose * Q v;
let cube := fun (A B C : K) =>
  A * B * C + B * C * A + C * A * B - A * C * B - C * B * A - B * A * C;
let orient := fun (x v w z : E4) =>
  (Matrix.of (fun i j : Fin 4 => (![x,v,w,z] j) i) : Matrix (Fin 4) (Fin 4) ℝ).det;
(∀ x : E4, readQ (Q x) = x ∧ (Q x).det = (‖x‖^2 : ℝ)) ∧
(∀ x : E4, ‖x‖ = 1 → Q x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
(∀ g : K, g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → ‖readQ g‖ = 1 ∧ Q (readQ g) = g) ∧
ContDiff ℝ ∞ Q ∧ (∀ x v : E4, fderiv ℝ Q x v = Q v) ∧
∀ x v w z : E4, ‖x‖ = 1 →
  Matrix.trace (cube (θ x v) (θ x w) (θ x z)) = (-12 : ℂ) * (orient x v w z : ℂ) := by
  intro E4 K I Q readQ θ cube orient
  refine ⟨fun x => ⟨read_quaternion x, quaternion_det x⟩,
    quaternion_mem_su2, original_su2_read_inverse, quaternion_smooth_and_deriv.1,
    quaternion_smooth_and_deriv.2, ?_⟩
  intro x v w z hx
  change Matrix.trace (alternatingCube ((quaternion x).conjTranspose * quaternion v)
    ((quaternion x).conjTranspose * quaternion w) ((quaternion x).conjTranspose * quaternion z)) =
    (-12 : ℂ) * ((orientedColumns x v w z).det : ℂ)
  rw [conjugate_product, conjugate_product, conjugate_product, quaternion_trace_cube,
    imaginary_orientation x v w z hx]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
