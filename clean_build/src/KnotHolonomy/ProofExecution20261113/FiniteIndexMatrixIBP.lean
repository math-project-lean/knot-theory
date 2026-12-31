import KnotHolonomy.ProofExecution20261113.LocalWeightedMatrixIBP

open Set Function MeasureTheory
open scoped BigOperators ContDiff ENNReal Classical InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd do let e ← IO.getStderr; e.putStrLn "B43:BEGIN:NOT_PASS"; e.flush

namespace KnotHolonomy.ProofExecution20261113.FiniteIndexMatrixIBP
universe u v

def finiteReindex (ι : Type u) [Fintype ι] :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)

theorem finiteReindex_value (ι : Type u) [Fintype ι] :
    finiteReindex ι = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι) := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B43:REINDEX:NOT_PASS"; e.flush

def matrixToFin {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (C : Matrix κ ι ℝ) : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card ι)) ℝ :=
  fun a b => C ((Fintype.equivFin κ).symm a) ((Fintype.equivFin ι).symm b)

def matrixAct {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (C : Matrix κ ι ℝ) (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (C.mulVec (WithLp.ofLp w))

theorem matrixToFin_value {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] :
    (matrixToFin : Matrix κ ι ℝ → Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card ι)) ℝ) =
      (fun C a b => C ((Fintype.equivFin κ).symm a) ((Fintype.equivFin ι).symm b)) := rfl

theorem matrixAct_value {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] :
    (matrixAct : Matrix κ ι ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) =
      (fun C w => WithLp.toLp 2 (C.mulVec (WithLp.ofLp w))) := rfl

private theorem matrix_reindex {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (C : Matrix κ ι ℝ) (w : EuclideanSpace ℝ ι) :
    finiteReindex κ (matrixAct C w) =
      LocalWeightedMatrixIBP.matrixAct (matrixToFin C) (finiteReindex ι w) := by
  ext a
  simp only [finiteReindex, LinearIsometryEquiv.piLpCongrLeft_apply, matrixAct,
    LocalWeightedMatrixIBP.matrixAct, matrixToFin, Matrix.mulVec, dotProduct,
    PiLp.toLp_apply, Equiv.piCongrLeft'_apply]
  exact Fintype.sum_equiv (Fintype.equivFin ι) _ _ (by intro b; simp)

private theorem transpose_reindex {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (C : Matrix κ ι ℝ) : matrixToFin C.transpose = (matrixToFin C).transpose := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B43:MATRIX:NOT_PASS"; e.flush

def localOperator {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ :=
  fun x => (∑ i : Fin n, matrixAct (A i x)
    (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i))) + matrixAct (B x) (f x)

def localAdjoint {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (rho : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι :=
  fun x => if x ∈ U then -(rho x)⁻¹ •
    (∑ i : Fin n, fderiv ℝ (fun y => rho y • matrixAct (A i y).transpose (psi y)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) + matrixAct (B x).transpose (psi x) else 0

theorem localOperator_value {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) :
    localOperator A B f = (fun x => (∑ i : Fin n, matrixAct (A i x)
      (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i))) + matrixAct (B x) (f x)) := rfl

theorem localAdjoint_value {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (rho : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ) :
    localAdjoint U rho A B psi = (fun x => if x ∈ U then -(rho x)⁻¹ •
      (∑ i : Fin n, fderiv ℝ (fun y => rho y • matrixAct (A i y).transpose (psi y)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)) + matrixAct (B x).transpose (psi x) else 0) := rfl

private theorem reindex_fderiv {ι : Type u} [Fintype ι] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => finiteReindex ι (f y)) x v = finiteReindex ι (fderiv ℝ f x v) := by
  have h := (finiteReindex ι).toContinuousLinearEquiv.comp_fderiv (f := f) (x := x)
  exact congrFun (congrArg DFunLike.coe h) v

theorem localOperator_reindex {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) :
    (fun x => finiteReindex κ (localOperator A B f x)) =
      LocalWeightedMatrixIBP.localOperator (fun i x => matrixToFin (A i x))
        (fun x => matrixToFin (B x)) (fun x => finiteReindex ι (f x)) := by
  funext x
  simp only [localOperator, LocalWeightedMatrixIBP.localOperator, map_add, map_sum,
    ← reindex_fderiv, matrix_reindex]

run_cmd do let e ← IO.getStderr; e.putStrLn "B43:OPERATOR:NOT_PASS"; e.flush

theorem localAdjoint_reindex {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (rho : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ) :
    (fun x => finiteReindex ι (localAdjoint U rho A B psi x)) =
      LocalWeightedMatrixIBP.localAdjoint U rho (fun i x => matrixToFin (A i x))
        (fun x => matrixToFin (B x)) (fun x => finiteReindex κ (psi x)) := by
  funext x
  by_cases hx : x ∈ U
  · simp only [localAdjoint, LocalWeightedMatrixIBP.localAdjoint, hx, ite_true,
      map_add, map_smul, map_sum, ← reindex_fderiv, matrix_reindex, transpose_reindex]
  · simp [localAdjoint, LocalWeightedMatrixIBP.localAdjoint, hx]

run_cmd do let e ← IO.getStderr; e.putStrLn "B43:ADJOINT:NOT_PASS"; e.flush

private theorem reindex_tsupport {ι : Type u} [Fintype ι] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) :
    tsupport (fun x => finiteReindex ι (f x)) = tsupport f := by
  unfold tsupport
  congr 1
  ext x
  simp only [Function.mem_support]
  constructor
  · intro h hz
    apply h
    rw [hz, map_zero]
  · intro h hz
    apply h
    apply (finiteReindex ι).injective
    simpa only [map_zero] using hz

theorem local_weighted_matrix_ibp {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (rho : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (psi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ)
    (hU : IsOpen U) (hrho : ContDiffOn ℝ ∞ rho U) (hpos : ∀ x ∈ U, 0 < rho x)
    (hA : ∀ i a b, ContDiffOn ℝ ∞ (fun x => A i x a b) U)
    (hB : ∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U)
    (hf : ContDiffOn ℝ ∞ f U) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ U) :
    ContDiff ℝ ∞ (localAdjoint U rho A B psi) ∧
    HasCompactSupport (localAdjoint U rho A B psi) ∧
    tsupport (localAdjoint U rho A B psi) ⊆ tsupport psi ∧
    (∫ x, inner ℝ (localOperator A B f x) (psi x) ∂(LocalWeightedMatrixIBP.localWeightedVolume U rho)) =
      ∫ x, inner ℝ (f x) (localAdjoint U rho A B psi x) ∂(LocalWeightedMatrixIBP.localWeightedVolume U rho) := by
  have hft : ContDiffOn ℝ ∞ (fun x => finiteReindex ι (f x)) U :=
    (finiteReindex ι).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  have hpst : ContDiff ℝ ∞ (fun x => finiteReindex κ (psi x)) :=
    (finiteReindex κ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hpsi
  have hct : HasCompactSupport (fun x => finiteReindex κ (psi x)) := by
    simpa [HasCompactSupport, reindex_tsupport] using hc
  have hst : tsupport (fun x => finiteReindex κ (psi x)) ⊆ U := by
    simpa [reindex_tsupport] using hs
  obtain ⟨hd, hdc, hds, hi⟩ := LocalWeightedMatrixIBP.local_weighted_matrix_ibp U rho
    (fun i x => matrixToFin (A i x)) (fun x => matrixToFin (B x))
    (fun x => finiteReindex ι (f x)) (fun x => finiteReindex κ (psi x))
    hU hrho hpos
    (fun i a b => hA i ((Fintype.equivFin κ).symm a) ((Fintype.equivFin ι).symm b))
    (fun a b => hB ((Fintype.equivFin κ).symm a) ((Fintype.equivFin ι).symm b))
    hft hpst hct hst
  rw [← localAdjoint_reindex] at hd hdc hds hi
  rw [← localOperator_reindex] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := (finiteReindex ι).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hd
    change ContDiff ℝ ∞ (fun x => (finiteReindex ι).symm
      (finiteReindex ι (localAdjoint U rho A B psi x))) at ht
    simpa only [Function.comp_def, (finiteReindex ι).symm_apply_apply] using ht
  · simpa [HasCompactSupport, reindex_tsupport] using hdc
  · simpa [reindex_tsupport] using hds
  · simpa only [(finiteReindex κ).inner_map_map, (finiteReindex ι).inner_map_map] using hi

run_cmd do let e ← IO.getStderr; e.putStrLn "B43:IBP:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.FiniteIndexMatrixIBP
run_cmd do let e ← IO.getStderr; e.putStrLn "B43:SOURCE_EOF:NOT_PASS"; e.flush
