import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 212000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTracelessFrameCorrectionIsSmoothWithoutChoosingAUnitaryLift

/-- Contract the two indices in the indicated order. The first product
gives two copies of B, the second product gives its scalar trace part. -/
private theorem matrixUnitContraction (B : Matrix2) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      (Matrix.single i j 1 : Matrix2) *
        ((Matrix.single j i 1 : Matrix2) * B - B * Matrix.single j i 1)) =
      B + B - Matrix.trace B • (1 : Matrix2) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply,
      Matrix.trace_fin_two, Matrix.smul_apply]

/-- Unitarity of the pointwise implementer suffices even though its own
determinant was left unspecified. -/
private theorem frameAlgebra
    (L : Matrix2 →L[ℝ] Matrix2) (D : Matrix2)
    (hRight : D * star D = 1) (hLeft : star D * D = 1)
    (hL : ∀ M, L M = D * M * star D) :
    (∀ M N, L (M * N) = L M * L N) ∧
    (∀ M ∈ SU2, L M ∈ SU2) := by
  have hMul : ∀ M N, L (M * N) = L M * L N := by
    intro M N
    rw [hL, hL, hL]
    calc
      D * (M * N) * star D = D * M * (star D * D) * N * star D := by
        rw [hLeft, mul_one, mul_assoc D M N]
      _ = D * M * star D * (D * N * star D) := by
        simp only [mul_assoc]
  have hOne : L 1 = 1 := by
    rw [hL, mul_one, hRight]
  have hStar : ∀ M, L (star M) = star (L M) := by
    intro M
    rw [hL, hL M, star_mul, star_mul, star_star, mul_assoc]
  have hDet : ∀ M, Matrix.det (L M) = Matrix.det M := by
    intro M
    have hD : Matrix.det D * Matrix.det (star D) = 1 := by
      rw [← Matrix.det_mul, hRight, Matrix.det_one]
    rw [hL, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, hD, one_mul]
  refine ⟨hMul, ?_⟩
  intro M hM
  have hU : star M * M = 1 := hM.1.1
  have hV : M * star M = 1 := hM.1.2
  have hS : Matrix.det M = 1 := hM.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change star (L M) * L M = 1
    rw [← hStar, ← hMul, hU, hOne]
  · change L M * star (L M) = 1
    rw [← hStar, ← hMul, hV, hOne]
  · change Matrix.det (L M) = 1
    rw [hDet, hS]

/-- Pull a commutator back through the frame at one point. Neither the
implementer nor the commutator parameter has to vary differentiably. -/
private theorem recoverParameter
    (L P : Matrix2 →L[ℝ] Matrix2) (D A : Matrix2)
    (hRight : D * star D = 1)
    (hL : ∀ M, L M = D * M * star D)
    (hMul : ∀ M N, L (M * N) = L M * L N)
    (hTr : Matrix.trace A = 0)
    (hP : ∀ M, P M = L M * A - A * L M) :
    (1 / 2 : ℝ) • (∑ i : Fin 2, ∑ j : Fin 2,
      L (Matrix.single i j 1) * P (Matrix.single j i 1)) = A := by
  let B := star D * A * D
  have hB : L B = A := by
    rw [hL]
    change D * (star D * A * D) * star D = A
    rw [← mul_assoc D, ← mul_assoc D, hRight, one_mul,
      mul_assoc, hRight, mul_one]
  have hZero : Matrix.trace B = 0 := by
    change Matrix.trace (star D * A * D) = 0
    rw [Matrix.trace_mul_comm (star D * A) D,
      ← mul_assoc, hRight, one_mul, hTr]
  let J : Fin 2 → Fin 2 → Matrix2 := fun i j => Matrix.single i j 1
  have hPull (M : Matrix2) : P M = L (M * B - B * M) := by
    rw [map_sub, hMul M B, hMul B M, hB, hP M]
  have hEntry (i j : Fin 2) :
      L (J i j) * P (J j i) =
        L (J i j * (J j i * B - B * J j i)) := by
    rw [hPull, ← hMul]
  have hContract :
      (∑ i, ∑ j, J i j * (J j i * B - B * J j i)) = B + B := by
    simpa only [hZero, zero_smul, sub_zero] using matrixUnitContraction B
  have hSum :
      (∑ i, ∑ j, L (J i j) * P (J j i)) = A + A := by
    calc
      _ = L (∑ i, ∑ j, J i j * (J j i * B - B * J j i)) := by
        simp only [map_sum, hEntry]
      _ = A + A := by rw [hContract, map_add, hB]
  change (1 / 2 : ℝ) • (∑ i, ∑ j, L (J i j) * P (J j i)) = A
  rw [hSum, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Each summand is assembled in operator space before applying it to
a direction. This keeps the differentiability statement in operator norm. -/
private theorem smoothContraction
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (T : E → Matrix2 →L[ℝ] Matrix2)
    (hW : IsOpen W) (hT : ContDiffOn ℝ ∞ T W) :
    ∃ R : E → E →L[ℝ] Matrix2, ContDiffOn ℝ ∞ R W ∧
      ∀ (x v : E), R x v =
        (1 / 2 : ℝ) • (∑ i : Fin 2, ∑ j : Fin 2,
          T x (Matrix.single i j 1) *
            fderiv ℝ T x v (Matrix.single j i 1)) := by
  let J : Fin 2 → Fin 2 → Matrix2 := fun i j => Matrix.single i j 1
  let ev : Fin 2 → Fin 2 → (Matrix2 →L[ℝ] Matrix2) →L[ℝ] Matrix2 :=
    fun i j => ContinuousLinearMap.apply ℝ Matrix2 (J i j)
  let left : Fin 2 → Fin 2 → E → Matrix2 →L[ℝ] Matrix2 :=
    fun i j x => matrixLeftMultiplication (T x (J i j))
  let right : Fin 2 → Fin 2 → E → E →L[ℝ] Matrix2 :=
    fun i j x => (ev j i).comp (fderiv ℝ T x)
  let term : Fin 2 → Fin 2 → E → E →L[ℝ] Matrix2 :=
    fun i j x => (left i j x).comp (right i j x)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ T) W :=
    hT.fderiv_of_isOpen hW (by simp)
  have hLeft (i j : Fin 2) : ContDiffOn ℝ ∞ (left i j) W := by
    have hJ : ContDiffOn ℝ ∞ (fun x => T x (J i j)) W :=
      hT.clm_apply contDiffOn_const
    exact matrixLeftMultiplication.contDiff.comp_contDiffOn hJ
  have hRight (i j : Fin 2) : ContDiffOn ℝ ∞ (right i j) W := by
    have hev : ContDiffOn ℝ ∞ (fun _ : E => ev j i) W := contDiffOn_const
    exact hev.clm_comp hD
  have hTerm (i j : Fin 2) : ContDiffOn ℝ ∞ (term i j) W :=
    (hLeft i j).clm_comp (hRight i j)
  let row : Fin 2 → E → E →L[ℝ] Matrix2 := fun i x => ∑ j, term i j x
  have hRow (i : Fin 2) : ContDiffOn ℝ ∞ (row i) W :=
    ContDiffOn.sum (f := term i) (s := Finset.univ) fun j _ => hTerm i j
  have hAll : ContDiffOn ℝ ∞ (fun x => ∑ i, row i x) W :=
    ContDiffOn.sum (f := row) (s := Finset.univ) fun i _ => hRow i
  refine ⟨fun x => (1 / 2 : ℝ) • ∑ i, row i x, hAll.const_smul _, ?_⟩
  intro x v
  have hApply (i j : Fin 2) :
      term i j x v = T x (J i j) * fderiv ℝ T x v (J j i) := by
    change matrixLeftMultiplication (T x (J i j))
      (fderiv ℝ T x v (J j i)) = _
    rw [matrixLeftMultiplication_apply]
  simp only [_root_.smul_apply, row,
    _root_.sum_apply, hApply, J]

/-- Differentiate the actual transformed gauge. The derivative of T acts
on the gauge value, and T acts on the gauge derivative. -/
private theorem gaugeDerivative
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → Matrix2 →L[ℝ] Matrix2) (x v : E) (A : Matrix2)
    (hT : DifferentiableAt ℝ T x)
    (hMul : ∀ M N, T x (M * N) = T x M * T x N)
    (hA : ∀ M, fderiv ℝ T x v M = T x M * A - A * T x M)
    (u : E → Matrix2) (a b : Matrix2)
    (hu : DifferentiableAt ℝ u x)
    (huv : fderiv ℝ u x v = u x * a - b * u x) :
    let g := fun z => T z (u z)
    DifferentiableAt ℝ g x ∧
      fderiv ℝ g x v = g x * (T x a + A) - (T x b + A) * g x := by
  let g := fun z => T z (u z)
  have hProd := hT.hasFDerivAt.clm_apply hu.hasFDerivAt
  have hDiff : DifferentiableAt ℝ g x := hProd.differentiableAt
  have hValue :
      fderiv ℝ g x v =
        T x (fderiv ℝ u x v) + fderiv ℝ T x v (u x) :=
    DFunLike.congr_fun hProd.fderiv v
  have hFirst : T x (fderiv ℝ u x v) =
      g x * T x a - T x b * g x := by
    rw [huv, map_sub, hMul, hMul]
  have hSecond : fderiv ℝ T x v (u x) =
      g x * A - A * g x := hA (u x)
  refine ⟨hDiff, ?_⟩
  change fderiv ℝ g x v = g x * (T x a + A) - (T x b + A) * g x
  calc
    fderiv ℝ g x v =
        (g x * T x a - T x b * g x) + (g x * A - A * g x) := by
      rw [hValue, hFirst, hSecond]
    _ = g x * (T x a + A) - (T x b + A) * g x := by
      rw [mul_add, add_mul]
      abel

theorem the_same_conjugation_on_the_full_matrix_space_recovers_the_true_traceless_shift_in_every_direction :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (W : Set E) (T : E → Matrix2 →L[ℝ] Matrix2),
    IsOpen W → ContDiffOn ℝ ∞ T W →
    (∀ x ∈ W, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
      ∀ M, T x M = D * M * star D) →
    ∃ R : E → E →L[ℝ] Matrix2, ContDiffOn ℝ ∞ R W ∧
      ∀ x ∈ W,
        (∀ M N, T x (M * N) = T x M * T x N) ∧
        (∀ M ∈ SU2, T x M ∈ SU2) ∧
        ∀ (v : E) (A : Matrix2), Matrix.trace A = 0 →
          (∀ M : Matrix2, fderiv ℝ T x v M = T x M * A - A * T x M) →
          R x v = A ∧
          ∀ (u : E → Matrix2) (a b : Matrix2), DifferentiableAt ℝ u x →
            fderiv ℝ u x v = u x * a - b * u x →
            let g := fun z => T z (u z)
            DifferentiableAt ℝ g x ∧
            fderiv ℝ g x v = g x * (T x a + R x v) - (T x b + R x v) * g x := by
  intro E _ _ W T hW hT hFrame
  obtain ⟨R, hR, hFormula⟩ := smoothContraction W T hW hT
  refine ⟨R, hR, ?_⟩
  intro x hx
  obtain ⟨D, hRight, hLeft, hL⟩ := hFrame x hx
  obtain ⟨hMul, hGroup⟩ := frameAlgebra (T x) D hRight hLeft hL
  refine ⟨hMul, hGroup, ?_⟩
  intro v A hTr hA
  have hRecover : R x v = A := by
    calc
      R x v = (1 / 2 : ℝ) • (∑ i : Fin 2, ∑ j : Fin 2,
          T x (Matrix.single i j 1) *
            fderiv ℝ T x v (Matrix.single j i 1)) :=
        hFormula x v
      _ = A :=
        recoverParameter (T x) (fderiv ℝ T x v) D A
          hRight hL hMul hTr hA
  refine ⟨hRecover, ?_⟩
  intro u a b hu huv
  have hAt : DifferentiableAt ℝ T x :=
    (hT.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  rw [hRecover]
  exact gaugeDerivative T x v A hAt hMul hA u a b hu huv

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTracelessFrameCorrectionIsSmoothWithoutChoosingAUnitaryLift
