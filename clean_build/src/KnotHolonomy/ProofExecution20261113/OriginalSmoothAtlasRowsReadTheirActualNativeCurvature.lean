import KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
import KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

noncomputable section

open Set
open scoped Classical _root_.Topology ContDiff BigOperators Matrix.Norms.Elementwise

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothAtlasRowsReadTheirActualNativeCurvature

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
  (the_actual_native_adjoint_matrix_read_has_its_same_linear_lift)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open S4StereographicTransitionPositive (transition jacobian)

def ExpectedWholeB2629 : Prop :=
  (
  ∀ (W : Set E4) (C : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V),
    IsOpen W →
    (∀ i, ContDiffOn ℝ ∞ (C i) W) →
    (∀ x ∈ W, ∀ i j, matrixRead (F x i j) =
      nativeMatrixCurvature (fun k y => matrixRead (C k y))
        (fun k m => derivativeRow (fun y => matrixRead (C m y)) k) i j x) →
    ∀ x ∈ W, ∀ i j, F x i j =
      curvatureRow (fun k => C k x)
        (fun k m => fderiv ℝ (C m) x (S4StereographicMetric.basis k)) i j
  ) ∧
  ∀ (b : E4) (fEnergy : E4 → ℝ) (Arad : Fin 4 → E4 → V)
    (Frad : E4 → Fin 4 → Fin 4 → V),
    let radRead := fun k x => matrixRead (Arad k x)
    let Pstar := {x : E4 | x ≠ 0}
    let Ainv := fun (k : Fin 4) x =>
      ∑ l : Fin 4, jacobian x l k • Arad l (transition x)
    let Finv := fun x (k l : Fin 4) =>
      ∑ i : Fin 4, ∑ j : Fin 4,
        (jacobian x i k * jacobian x j l) • Frad (transition x) i j
    let AinvRead := fun k x => matrixRead (Ainv k x)
    let fInv := fun x => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x - b)
    let radCurvature := fun x i j =>
      curvatureRow (fun k => Arad k x)
        (fun k m => fderiv ℝ (Arad m) x (S4StereographicMetric.basis k)) i j
    let invCurvature := fun x i j =>
      curvatureRow (fun k => Ainv k x)
        (fun k m => fderiv ℝ (Ainv m) x (S4StereographicMetric.basis k)) i j
    (∀ k, ContDiff ℝ ∞ (Arad k)) →
    (∀ x, (∀ k l, matrixRead (Frad x k l) =
        nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x ∧
        Frad x k l = -Frad x l k) ∧
      (∀ q : Fin 6, Frad x (pairFirst q) (pairSecond q) +
        Frad x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (Frad x) = fEnergy (x - b)) →
    (∀ k, ContDiffOn ℝ ∞ (Ainv k) Pstar) →
    (∀ x ∈ Pstar,
      (∀ k l, matrixRead (Finv x k l) =
        nativeMatrixCurvature AinvRead (fun j k => derivativeRow (AinvRead k) j) k l x ∧
        Finv x k l = -Finv x l k) ∧
      (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
        Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (Finv x) = fInv x) →
    (∀ x,
      (∀ k l, Frad x k l = radCurvature x k l ∧ radCurvature x k l = -radCurvature x l k) ∧
      (∀ q : Fin 6, radCurvature x (pairFirst q) (pairSecond q) +
        radCurvature x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (radCurvature x) = fEnergy (x - b)) ∧
    (∀ x ∈ Pstar,
      (∀ k l, Finv x k l = invCurvature x k l ∧ invCurvature x k l = -invCurvature x l k) ∧
      (∀ q : Fin 6, invCurvature x (pairFirst q) (pairSecond q) +
        invCurvature x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (invCurvature x) = fInv x)


open private entriesOfOperator elementwiseOfEntries from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

set_option backward.isDefEq.respectTransparency false in
private theorem read_native_curvature_on_open :
  ∀ (W : Set E4) (C : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V),
    IsOpen W →
    (∀ i, ContDiffOn ℝ ∞ (C i) W) →
    (∀ x ∈ W, ∀ i j, matrixRead (F x i j) =
      nativeMatrixCurvature (fun k y => matrixRead (C k y))
        (fun k m => derivativeRow (fun y => matrixRead (C m y)) k) i j x) →
    ∀ x ∈ W, ∀ i j, F x i j =
      curvatureRow (fun k => C k x)
        (fun k m => fderiv ℝ (C m) x (S4StereographicMetric.basis k)) i j := by
  intro W C F hW hSmooth hMatrix x hx i j
  obtain ⟨reader⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  let read : V →L[ℝ] Matrix2 := elementwiseOfEntries.comp (entriesOfOperator.comp reader.read)
  have hRead (v : V) : read v = matrixRead v := by
    change reader.read v = matrixRead v
    exact reader.read_exact v
  obtain ⟨hInjective, hSub, hAdd, hBracket, _⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  have hDerivative (k m : Fin 4) :
      derivativeRow (fun y => matrixRead (C m y)) k x =
        matrixRead (fderiv ℝ (C m) x (S4StereographicMetric.basis k)) := by
    have hDiff :=
      ((hSmooth m).differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
    have hReadDerivative : fderiv ℝ (fun y => read (C m y)) x =
        read.comp (fderiv ℝ (C m) x) :=
      (read.hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
    have hReadFun : (fun y => read (C m y)) = fun y => matrixRead (C m y) :=
      funext fun y => hRead (C m y)
    rw [derivativeRow, ← hReadFun, hReadDerivative, ContinuousLinearMap.comp_apply, hRead]
  apply hInjective
  rw [hMatrix x hx i j]
  simp only [nativeMatrixCurvature, curvatureRow, hDerivative, hSub, hAdd, hBracket]

theorem the_same_original_atlas_smooth_rows_read_their_actual_native_curvature :
    ExpectedWholeB2629 := by
  refine ⟨read_native_curvature_on_open, ?_⟩
  intro b fEnergy Arad Frad radRead Pstar Ainv Finv AinvRead fInv radCurvature invCurvature
    hArad hFrad hAinv hFinv
  have hRad (x : E4) (i j : Fin 4) : Frad x i j = radCurvature x i j :=
    read_native_curvature_on_open univ Arad Frad isOpen_univ (fun k => (hArad k).contDiffOn)
      (fun y _ k l => ((hFrad y).1 k l).1) x (mem_univ x) i j
  have hPstar : IsOpen Pstar := by
    change IsOpen (({(0 : E4)} : Set E4)ᶜ)
    exact isOpen_compl_singleton
  have hInv (x : E4) (hx : x ∈ Pstar) (i j : Fin 4) : Finv x i j = invCurvature x i j :=
    read_native_curvature_on_open Pstar Ainv Finv hPstar hAinv
      (fun y hy k l => ((hFinv y hy).1 k l).1) x hx i j
  constructor
  · intro x
    have hRows : radCurvature x = Frad x := funext fun i => funext fun j => (hRad x i j).symm
    refine ⟨fun i j => ⟨hRad x i j, ?_⟩, ?_⟩
    · simpa only [hRows] using ((hFrad x).1 i j).2
    · simpa only [hRows] using (hFrad x).2
  · intro x hx
    have hRows : invCurvature x = Finv x := funext fun i => funext fun j => (hInv x hx i j).symm
    refine ⟨fun i j => ⟨hInv x hx i j, ?_⟩, ?_⟩
    · simpa only [hRows] using ((hFinv x hx).1 i j).2
    · simpa only [hRows] using (hFinv x hx).2

end KnotHolonomy.ProofExecution20261113.OriginalSmoothAtlasRowsReadTheirActualNativeCurvature
