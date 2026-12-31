import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalTracelessSkewMatrixHasItsActualSU2Exponential

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ)

abbrev Unitary2 := Matrix.unitaryGroup (Fin 2) ℂ

def phaseDiagonal (d : Fin 2 → ℝ) : Matrix2 :=
  Matrix.diagonal (fun i => Complex.I * (d i : ℂ))

def exponentDiagonal (d : Fin 2 → ℝ) : Matrix2 :=
  Matrix.diagonal (fun i => Complex.exp (Complex.I * (d i : ℂ)))

def expTerms (T : Matrix2) (n : ℕ) : Matrix2 :=
  ((n.factorial : ℝ)⁻¹) • T ^ n

def ExpectedActualTracelessSkewDiagonal : Prop :=
  ∀ A : Matrix2, star A = -A → Matrix.trace A = 0 →
    ∃ (P : Unitary2) (d : Fin 2 → ℝ),
      (∑ i, d i) = 0 ∧ A = (P : Matrix2) * phaseDiagonal d * star (P : Matrix2)

def ExpectedActualDiagonalSeriesValues : Prop :=
  ∀ (A : Matrix2) (P : Unitary2) (d : Fin 2 → ℝ),
    A = (P : Matrix2) * phaseDiagonal d * star (P : Matrix2) →
    HasSum (expTerms A) ((P : Matrix2) * exponentDiagonal d * star (P : Matrix2)) ∧
    HasSum (expTerms (-A)) ((P : Matrix2) * exponentDiagonal (-d) * star (P : Matrix2)) ∧
    star ((P : Matrix2) * exponentDiagonal d * star (P : Matrix2)) =
      (P : Matrix2) * exponentDiagonal (-d) * star (P : Matrix2)

def ExpectedActualTracelessSkewExponentialSU2 : Prop :=
  ∀ A : Matrix2, star A = -A → Matrix.trace A = 0 →
    ∃! U : SU2, HasSum (expTerms A) (U : Matrix2) ∧
      HasSum (expTerms (-A)) ((U⁻¹ : SU2) : Matrix2)

def ExpectedActualAlmostEverywhereSU2Lift : Prop :=
  ∀ (A G : E4 → Matrix2), AEMeasurable G μ →
    (∀ᵐ x ∂μ, star (A x) = -(A x) ∧ Matrix.trace (A x) = 0 ∧
      HasSum (expTerms (A x)) (G x)) →
    ∃ U : E4 → SU2, AEMeasurable U μ ∧
      ((fun x : E4 => (U x : Matrix2)) =ᵐ[μ] G) ∧
      (∀ᵐ x ∂μ, HasSum (expTerms (-(A x))) (((U x)⁻¹ : SU2) : Matrix2))

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private theorem hermitian_imaginary_rotation (A : Matrix2) (hA : star A = -A) :
    Matrix.IsHermitian ((-Complex.I) • A) := by
  change star ((-Complex.I) • A) = (-Complex.I) • A
  rw [star_smul, hA]
  simp

theorem the_same_traceless_skew_matrix_has_its_actual_diagonalization :
    ExpectedActualTracelessSkewDiagonal := by
  intro A hSkew hTr
  let H : Matrix2 := (-Complex.I) • A
  have hH : H.IsHermitian := hermitian_imaginary_rotation A hSkew
  let P : Unitary2 := hH.eigenvectorUnitary
  let d : Fin 2 → ℝ := hH.eigenvalues
  have hTraceH : H.trace = 0 := by
    rw [show H = (-Complex.I) • A from rfl, Matrix.trace_smul, hTr, smul_zero]
  have hSumC : (∑ i : Fin 2, (d i : ℂ)) = 0 :=
    hH.trace_eq_sum_eigenvalues.symm.trans hTraceH
  have hSum : (∑ i : Fin 2, d i) = 0 := by
    exact_mod_cast hSumC
  let R : Matrix2 := Matrix.diagonal (fun i => (d i : ℂ))
  have hSpec : H = (P : Matrix2) * R * star (P : Matrix2) := by
    have hCoe : (RCLike.ofReal ∘ hH.eigenvalues : Fin 2 → ℂ) = (fun i => (d i : ℂ)) := by
      funext i
      rfl
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hCoe] at h
    exact h
  have hPhase : Complex.I • R = phaseDiagonal d := by
    change Complex.I • Matrix.diagonal (fun i => (d i : ℂ)) = _
    rw [← Matrix.diagonal_smul]
    rfl
  refine ⟨P, d, hSum, ?_⟩
  calc
    A = Complex.I • H := by
      simp only [H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    _ = Complex.I • ((P : Matrix2) * R * star (P : Matrix2)) := congrArg (Complex.I • ·) hSpec
    _ = (P : Matrix2) * (Complex.I • R) * star (P : Matrix2) := by
      rw [mul_smul_comm, smul_mul_assoc]
    _ = _ := by rw [hPhase]

private theorem phaseDiagonal_neg (d : Fin 2 → ℝ) :
    phaseDiagonal (-d) = -phaseDiagonal d := by
  simp only [phaseDiagonal, Matrix.diagonal_neg, Pi.neg_apply, Complex.ofReal_neg, mul_neg]

private theorem star_exponentDiagonal (d : Fin 2 → ℝ) :
    star (exponentDiagonal d) = exponentDiagonal (-d) := by
  simp only [exponentDiagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  change star (Complex.exp (Complex.I * (d i : ℂ))) = Complex.exp (Complex.I * ((-d) i : ℂ))
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, neg_mul, mul_neg]

private theorem star_conjugated_exponential (P : Unitary2) (d : Fin 2 → ℝ) :
    star ((P : Matrix2) * exponentDiagonal d * star (P : Matrix2)) =
      (P : Matrix2) * exponentDiagonal (-d) * star (P : Matrix2) := by
  simp only [star_mul, star_star, star_exponentDiagonal, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup in
private theorem exp_unitary_conj (P : Unitary2) (T : Matrix2) :
    NormedSpace.exp ((P : Matrix2) * T * star (P : Matrix2)) =
      (P : Matrix2) * NormedSpace.exp T * star (P : Matrix2) := by
  let Q : Matrix2ˣ := Unitary.toUnits P
  exact Matrix.exp_units_conj Q T

private theorem exp_phaseDiagonal (d : Fin 2 → ℝ) :
    NormedSpace.exp (phaseDiagonal d) = exponentDiagonal d := by
  simp only [phaseDiagonal, exponentDiagonal, Matrix.exp_diagonal, Pi.exp_def,
    ← Complex.exp_eq_exp_ℂ]

open scoped Matrix.Norms.Operator in
private theorem matrix_exp_hasSum (T : Matrix2) :
    HasSum (expTerms T) (NormedSpace.exp T) := by
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T

theorem the_same_diagonalized_matrix_has_its_actual_exponential_rows :
    ExpectedActualDiagonalSeriesValues := by
  intro A P d hA
  have hNeg : -A = (P : Matrix2) * phaseDiagonal (-d) * star (P : Matrix2) := by
    rw [hA]
    simp only [phaseDiagonal_neg, mul_neg, neg_mul]
  have hExp : NormedSpace.exp A =
      (P : Matrix2) * exponentDiagonal d * star (P : Matrix2) := by
    rw [hA, exp_unitary_conj, exp_phaseDiagonal]
  have hExpNeg : NormedSpace.exp (-A) =
      (P : Matrix2) * exponentDiagonal (-d) * star (P : Matrix2) := by
    rw [hNeg, exp_unitary_conj, exp_phaseDiagonal]
  exact ⟨hExp ▸ matrix_exp_hasSum A, hExpNeg ▸ matrix_exp_hasSum (-A),
    star_conjugated_exponential P d⟩

private theorem exponentDiagonal_opposite_mul (d : Fin 2 → ℝ) :
    exponentDiagonal d * exponentDiagonal (-d) = 1 := by
  simp only [exponentDiagonal, Matrix.diagonal_mul_diagonal]
  have h (i : Fin 2) :
      Complex.exp (Complex.I * (d i : ℂ)) *
        Complex.exp (Complex.I * ((-d) i : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [show (fun i => Complex.exp (Complex.I * (d i : ℂ)) *
      Complex.exp (Complex.I * ((-d) i : ℂ))) = (fun _ => 1) from funext h]
  exact Matrix.diagonal_one

private theorem det_exponentDiagonal (d : Fin 2 → ℝ) (hd : (∑ i, d i) = 0) :
    (exponentDiagonal d).det = 1 := by
  have hSum : (∑ i : Fin 2, (d i : ℂ)) = 0 := by
    exact_mod_cast hd
  rw [exponentDiagonal, Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum, hSum]
  simp

private theorem conjugated_exponential_mem_specialUnitary
    (P : Unitary2) (d : Fin 2 → ℝ) (hd : (∑ i, d i) = 0) :
    (P : Matrix2) * exponentDiagonal d * star (P : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hLeft : star (P : Matrix2) * (P : Matrix2) = 1 := Unitary.coe_star_mul_self P
  have hRight : (P : Matrix2) * star (P : Matrix2) = 1 := Unitary.coe_mul_star_self P
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [star_conjugated_exponential]
    calc
      _ = (P : Matrix2) * (exponentDiagonal d *
          (star (P : Matrix2) * (P : Matrix2)) * exponentDiagonal (-d)) * star (P : Matrix2) := by
        simp only [mul_assoc]
      _ = 1 := by rw [hLeft, mul_one, exponentDiagonal_opposite_mul, mul_one, hRight]
  · have hP : (P : Matrix2).det * (star (P : Matrix2)).det = 1 := by
      rw [← Matrix.det_mul, hRight, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, det_exponentDiagonal d hd, mul_one, hP]

theorem the_same_traceless_skew_exponential_has_its_actual_su2_value :
    ExpectedActualTracelessSkewExponentialSU2 := by
  intro A hSkew hTr
  obtain ⟨P, d, hd, hA⟩ :=
    the_same_traceless_skew_matrix_has_its_actual_diagonalization A hSkew hTr
  obtain ⟨hSum, hNeg, hStar⟩ :=
    the_same_diagonalized_matrix_has_its_actual_exponential_rows A P d hA
  let U : SU2 := ⟨(P : Matrix2) * exponentDiagonal d * star (P : Matrix2),
    conjugated_exponential_mem_specialUnitary P d hd⟩
  have hInv : ((U⁻¹ : SU2) : Matrix2) =
      (P : Matrix2) * exponentDiagonal (-d) * star (P : Matrix2) := hStar
  refine ⟨U, ⟨hSum, hInv.symm ▸ hNeg⟩, ?_⟩
  intro V hV
  exact Subtype.ext (hV.1.unique hSum)

private theorem actual_special_unitary_isClosed :
    IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  obtain ⟨mulR, starR, detPairR, hMul, hStar, _, hDet⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hMulStar : Continuous (fun M : Matrix2 => M * star M) := by
    have hCont : Continuous (fun M : Matrix2 => mulR M (starR M)) :=
      mulR.continuous₂.comp (continuous_id.prodMk starR.continuous)
    simpa only [hMul, hStar] using hCont
  have hDetCont : Continuous (Matrix.det : Matrix2 → ℂ) := by
    have hCont : Continuous (fun M : Matrix2 => detPairR M M) :=
      detPairR.continuous₂.comp (continuous_id.prodMk continuous_id)
    have hScale : (fun M : Matrix2 => (1 / 2 : ℂ) * detPairR M M) = Matrix.det := by
      funext M
      rw [hDet]
      ring
    rw [← hScale]
    exact continuous_const.mul hCont
  have hSet : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
      {M : Matrix2 | M * star M = 1} ∩ {M : Matrix2 | M.det = 1} := by
    ext M
    exact Matrix.mem_specialUnitaryGroup_iff.trans
      (and_congr Matrix.mem_unitaryGroup_iff Iff.rfl)
  rw [hSet]
  exact (isClosed_eq hMulStar continuous_const).inter (isClosed_eq hDetCont continuous_const)

theorem the_same_measured_matrix_exponential_has_its_actual_su2_lift :
    ExpectedActualAlmostEverywhereSU2Lift := by
  classical
  intro A G hG hRows
  let S : Set Matrix2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
  have hGMem : ∀ᵐ x ∂μ, G x ∈ S := by
    filter_upwards [hRows] with x hx
    obtain ⟨U, hU, _⟩ :=
      the_same_traceless_skew_exponential_has_its_actual_su2_value (A x) hx.1 hx.2.1
    rw [hx.2.2.unique hU.1]
    exact U.property
  let G₀ := hG.mk G
  let good : Set E4 := G₀ ⁻¹' S
  have hGood : MeasurableSet good :=
    hG.measurable_mk actual_special_unitary_isClosed.measurableSet
  let V : E4 → Matrix2 := good.piecewise G₀ (fun _ => 1)
  have hV : Measurable V := hG.measurable_mk.piecewise hGood measurable_const
  have hVMem (x : E4) : V x ∈ S := by
    change good.piecewise G₀ (fun _ => 1) x ∈ S
    by_cases hx : x ∈ good
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).one_mem
  let U : E4 → SU2 := fun x => ⟨V x, hVMem x⟩
  have hU : Measurable U := Measurable.subtype_mk hV
  have hRead : (fun x : E4 => (U x : Matrix2)) =ᵐ[μ] G := by
    filter_upwards [hG.ae_eq_mk, hGMem] with x hx hmem
    have hxGood : x ∈ good := by
      change G₀ x ∈ S
      change G x = G₀ x at hx
      rw [← hx]
      exact hmem
    change good.piecewise G₀ (fun _ => 1) x = G x
    rw [Set.piecewise_eq_of_mem _ _ _ hxGood]
    exact hx.symm
  refine ⟨U, hU.aemeasurable, hRead, ?_⟩
  filter_upwards [hRead, hRows] with x hx hrow
  obtain ⟨Q, hQ, _⟩ :=
    the_same_traceless_skew_exponential_has_its_actual_su2_value (A x) hrow.1 hrow.2.1
  have hUQ : U x = Q := Subtype.ext (hx.trans (hrow.2.2.unique hQ.1))
  rw [hUQ]
  exact hQ.2

#print axioms the_same_traceless_skew_matrix_has_its_actual_diagonalization
#print axioms the_same_diagonalized_matrix_has_its_actual_exponential_rows
#print axioms the_same_traceless_skew_exponential_has_its_actual_su2_value
#print axioms the_same_measured_matrix_exponential_has_its_actual_su2_lift


end KnotHolonomy.ProofExecution20261113.OriginalPhysicalTracelessSkewMatrixHasItsActualSU2Exponential
