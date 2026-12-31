import KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge
import KnotHolonomy.ProofExecution20261113.OriginalCharacteristicPatchesKeepTheirActualOrientedChartValues

noncomputable section

open Set Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Matrix.Norms.Elementwise
open scoped Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalMarkedOperatorGaugeHasItsActualMatrixAndLine

def ExpectedWholeB2695 : Prop :=
  let E4 := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let basis := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℂ) : V)
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (f : Op) =>
    (∀ v w : V, inner ℂ (f v) (f w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (f v) (f w) = twoDet v w
  ∃ matrix : Op →L[ℝ] Mat,
    (∀ f i j, matrix f i j = f (basis j) i) ∧
    matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
    (∀ f : Op, SU f → (matrix f)ᴴ * matrix f = 1 ∧
      matrix f * (matrix f)ᴴ = 1 ∧ (matrix f).det = 1) ∧
    ∀ (O : Set E4) (Oaxis : Set E2) (Fout : Set E4) (axisEmbed : E2 → E4)
      (g : E4 → Op) (c firstLine : Op),
      IsOpen O → IsOpen Oaxis → Fout ⊆ O → MapsTo axisEmbed Oaxis O →
      ContDiffOn ℝ ∞ axisEmbed Oaxis → ContDiffOn ℝ ∞ g O →
      (∀ x ∈ O, SU (g x)) →
      (∀ v : V, firstLine v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
      (∀ z ∈ Oaxis, Commute firstLine (g (axisEmbed z))) →
      (∀ x ∈ Fout, g x = c) →
      let M := fun x => matrix (g x)
      let Minv := fun x => (M x)ᴴ
      ContDiffOn ℝ ∞ M O ∧ ContDiffOn ℝ ∞ Minv O ∧
      (∀ x ∈ O, M x * Minv x = 1 ∧ Minv x * M x = 1 ∧ (M x).det = 1) ∧
      (∀ x ∈ Fout, M x = matrix c) ∧
      ∃ phase : E2 → Circle,
        ContDiffOn ℝ ∞ (fun z => (phase z : ℂ)) Oaxis ∧
        (∀ z ∈ Oaxis,
          (phase z : ℂ) = M (axisEmbed z) 0 0 ∧
          M (axisEmbed z) = Matrix.diagonal ![(phase z : ℂ), (phase z : ℂ)⁻¹]) ∧
        (∀ z ∈ Oaxis, ∀ v : E2,
          fderiv ℝ (fun y => (phase y : ℂ)) z v =
            fderiv ℝ (fun y => M (axisEmbed y) 0 0) z v) ∧
        ∀ z ∈ Oaxis, axisEmbed z ∈ Fout → (phase z : ℂ) = matrix c 0 0

open private ordered_first_read from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge

private abbrev Model := SU2Model
private abbrev Operator := Model →L[ℂ] Model
private abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev orderedBasis := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev standardVector (j : Fin 2) : Model := EuclideanSpace.single j 1

private def readMatrix : Operator →L[ℝ] Matrix2 :=
  let linear : Operator ≃ₗ[ℂ] (Model →ₗ[ℂ] Model) := LinearMap.toContinuousLinearMap.symm
  let coordinates := LinearMap.toMatrix orderedBasis.toBasis orderedBasis.toBasis
  ((linear.trans coordinates).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

private theorem read_matrix_entry (f : Operator) (i j : Fin 2) :
    readMatrix f i j = f (standardVector j) i := by
  change LinearMap.toMatrix orderedBasis.toBasis orderedBasis.toBasis f.toLinearMap i j = _
  rw [LinearMap.toMatrix_apply]
  change (orderedBasis.repr (f (orderedBasis j))) i = _
  rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

private theorem read_matrix_one : readMatrix 1 = 1 :=
  LinearMap.toMatrix_one orderedBasis.toBasis

private theorem read_matrix_mul (f g : Operator) : readMatrix (f * g) = readMatrix f * readMatrix g :=
  LinearMap.toMatrix_mul orderedBasis.toBasis f.toLinearMap g.toLinearMap

private theorem read_matrix_adjoint (f : Operator) :
    readMatrix f.adjoint = (readMatrix f)ᴴ := by
  have h := LinearMap.toMatrix_adjoint orderedBasis orderedBasis f.toLinearMap
  rw [ContinuousLinearMap.adjoint_toLinearMap] at h
  exact h

private def matrixAdjoint : Matrix2 →L[ℝ] Matrix2 :=
  (({ toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by
        intro r m
        simp } : Matrix2 →ₗ[ℝ] Matrix2)).toContinuousLinearMap

private def firstEntry : Matrix2 →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2)).toContinuousLinearMap

private theorem axis_matrix_off_diagonal (f firstLine : Operator)
    (hComm : Commute firstLine f)
    (hFirst : ∀ v : Model, firstLine v = EuclideanSpace.single (0 : Fin 2) (v 0)) :
    readMatrix f 0 1 = 0 ∧ readMatrix f 1 0 = 0 := by
  have hZero : (EuclideanSpace.single (0 : Fin 2) (0 : ℂ) : Model) = 0 := by
    ext i
    simp [PiLp.single_apply]
  have h01 := congrArg (fun v : Model => v 0) (ordered_first_read hComm hFirst (standardVector 1))
  have h10 := congrArg (fun v : Model => v 1) (ordered_first_read hComm hFirst (standardVector 0))
  constructor
  · rw [read_matrix_entry]
    simpa [standardVector, PiLp.single_apply, hZero] using h01.symm
  · rw [read_matrix_entry]
    simpa [standardVector, PiLp.single_apply] using h10

private theorem first_entry_unit_norm (m : Matrix2) (hUnit : mᴴ * m = 1)
    (hOff : m 1 0 = 0) : ‖m 0 0‖ = 1 := by
  have hEntry := congrArg (fun q : Matrix2 => q 0 0) hUnit
  have hCoeff : star (m 0 0) * m 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hOff] using hEntry
  have hNormProd := congrArg (fun a : ℂ => ‖a‖) hCoeff
  rw [norm_mul, norm_star, norm_one] at hNormProd
  nlinarith [norm_nonneg (m 0 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem the_same_marked_operator_gauge_has_its_actual_matrix_and_line : ExpectedWholeB2695 := by
  classical
  delta ExpectedWholeB2695
  intro E4 E2 V Op Mat basis twoDet SU
  have hSU (f : Op) (hf : SU f) :
      (readMatrix f)ᴴ * readMatrix f = 1 ∧
      readMatrix f * (readMatrix f)ᴴ = 1 ∧ (readMatrix f).det = 1 := by
    have hCompose : f.adjoint * f = 1 := by
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℂ
      intro w
      change inner ℂ w (f.adjoint (f v)) = inner ℂ w v
      rw [ContinuousLinearMap.adjoint_inner_right, hf.1]
    have hInv : (readMatrix f)ᴴ * readMatrix f = 1 := by
      rw [← read_matrix_adjoint, ← read_matrix_mul, hCompose, read_matrix_one]
    refine ⟨hInv, mul_eq_one_comm.mp hInv, ?_⟩
    rw [Matrix.det_fin_two, read_matrix_entry, read_matrix_entry, read_matrix_entry, read_matrix_entry]
    simpa [twoDet, basis, standardVector, PiLp.single_apply, mul_comm] using hf.2 (basis 0) (basis 1)
  refine ⟨readMatrix, read_matrix_entry, read_matrix_one, read_matrix_mul, hSU, ?_⟩
  intro O Oaxis Fout axisEmbed g c firstLine hO hOaxis hF hMap hEmbed hg hSpecial hFirst hComm hOutside M Minv
  have hM : ContDiffOn ℝ ∞ M O := readMatrix.contDiff.comp_contDiffOn hg
  have hMinv : ContDiffOn ℝ ∞ Minv O := matrixAdjoint.contDiff.comp_contDiffOn hM
  have hAxisEntry : ContDiffOn ℝ ∞ (fun z => M (axisEmbed z) 0 0) Oaxis :=
    firstEntry.contDiff.comp_contDiffOn (hM.comp hEmbed hMap)
  have hOff (z : E2) (hz : z ∈ Oaxis) :
      M (axisEmbed z) 0 1 = 0 ∧ M (axisEmbed z) 1 0 = 0 :=
    axis_matrix_off_diagonal (g (axisEmbed z)) firstLine (hComm z hz) hFirst
  have hNorm (z : E2) (hz : z ∈ Oaxis) : ‖M (axisEmbed z) 0 0‖ = 1 :=
    first_entry_unit_norm (readMatrix (g (axisEmbed z))) (hSU _ (hSpecial _ (hMap hz))).1 (hOff z hz).2
  let phase (z : E2) : Circle :=
    if hz : z ∈ Oaxis then
      ⟨M (axisEmbed z) 0 0, mem_sphere_zero_iff_norm.mpr (hNorm z hz)⟩
    else 1
  have hPhase (z : E2) (hz : z ∈ Oaxis) : (phase z : ℂ) = M (axisEmbed z) 0 0 := by
    simp only [phase, dite_eq_left hz]
  refine ⟨hM, hMinv, (fun x hx => ⟨(hSU _ (hSpecial x hx)).2.1,
    (hSU _ (hSpecial x hx)).1, (hSU _ (hSpecial x hx)).2.2⟩),
    (fun x hx => congrArg readMatrix (hOutside x hx)), phase, hAxisEntry.congr hPhase, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h01, h10⟩ := hOff z hz
    have hDet : (M (axisEmbed z)).det = 1 := (hSU _ (hSpecial _ (hMap hz))).2.2
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hDet
    have hNonzero : M (axisEmbed z) 0 0 ≠ 0 := by
      intro hz0
      have hv := hNorm z hz
      rw [hz0, norm_zero] at hv
      exact zero_ne_one hv
    have h11 : M (axisEmbed z) 1 1 = (M (axisEmbed z) 0 0)⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hNonzero).2 (by simpa [mul_comm] using hDet)
    refine ⟨hPhase z hz, ?_⟩
    rw [hPhase z hz]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using h01
    · simpa using h10
    · simpa using h11
  · intro z hz v
    have hEq : EqOn (fun y => (phase y : ℂ)) (fun y => M (axisEmbed y) 0 0) Oaxis :=
      fun y hy => hPhase y hy
    have hLocal := hEq.eventuallyEq_of_mem (hOaxis.mem_nhds hz)
    exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) hLocal.fderiv_eq
  · intro z hz hOuter
    exact (hPhase z hz).trans (congrArg (fun f : Op => readMatrix f 0 0) (hOutside _ hOuter))

end KnotHolonomy.ProofExecution20261113.OriginalMarkedOperatorGaugeHasItsActualMatrixAndLine
