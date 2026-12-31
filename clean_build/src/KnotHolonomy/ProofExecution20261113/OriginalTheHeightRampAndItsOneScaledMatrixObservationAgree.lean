import KnotHolonomy.ProofExecution20261113.OriginalOneShiftedFrameReadsTheThirdCoefficientInTheSameGauge

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise Classical ContDiff

local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalOneShiftedFrameReadsTheThirdCoefficientInTheSameGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalTheHeightRampAndItsOneScaledMatrixObservationAgree

universe u

theorem the_height_ramp_and_its_one_scaled_matrix_observation_agree :
  ∀ (W Vset : Set E₄), IsOpen W → MeasurableSet Vset → Vset ⊆ W →
  ∀ (Yend : Type) (st : Yend → EuclideanSpace ℝ (Fin 3))
    (π₀ : ℕ → E₄ → ℝ × Yend) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (aBase : ℕ) (dIdx j : ℕ → ℕ) (s : E₄ → ℝ)
    (g' : ℕ × ℕ → E₄ → ℍᵣ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
  (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
  (∀ z ∈ W, R z 1 = 1) →
  let χ := fun n z => ((π₀ n z).1, st (π₀ n z).2)
  let enc := fun p : ℝ × Yend => J.symm (p.1, st p.2)
  let g := fun n => g' (aBase, dIdx n)
  let Q := fun n => qOrig (dIdx n)
  let q := fun n z => qOrig (dIdx n) (s z + (j n : ℝ) - 3)
  let V := fun n (p : F₃) => (1 - Q n p.1) • (ε₀ • g n (J.symm p)) + Q n p.1 • (1 : ℍᵣ)
  let G := fun n p => ‖V n p‖⁻¹ • V n p
  let W₀ := fun n z => ε₀ • R z (g' (aBase, dIdx n) (enc (π₀ n z)))
  let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : ℍᵣ)
  let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
  ∀ (D : ℕ → E₄ → Fin 4 → F₃) (B A Z : ℕ → E₄ → Fin 4 → ℍᵣ)
    (M : E₄ → Matrix (Fin 4) (Fin 4) ℝ) (C Bc : Fin 4 → E₄ → ℍᵣ)
    (Ac : ℕ → Fin 4 → E₄ → ℍᵣ)
    (c : ℕ → ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2)
    (H : Type u) (T : ℕ → E₄ → (E₄ → E₄) → H) (matrixRead : H → Matrix2)
    (α : E₄ → E₄) (t : ℝ) (L : E₄ ≃L[ℝ] E₄),
  let mat := fun n (l : Fin 4) z =>
    matrixRead (T n (α z) (fun _ => t • L (EuclideanSpace.single l (1 : ℝ))))
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    let p := χ n z
    DifferentiableAt ℝ (G n) p ∧
    (∀ k, fderiv ℝ (G n) p (D n z k) + B n z k * G n p -
      G n p * A n z k + Z n z k * G n p = 0)) →
  (∀ n, ∀ z ∈ W,
    let ψ := J.symm ∘ χ n
    ContDiffAt ℝ 1 ψ z ∧
    fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
    ∀ i, fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M z k i • J.symm (D n z k)) →
  ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearEquiv.toContinuousLinearMap) W →
  (∀ z ∈ W, ∀ x y, R z (x * y) = R z x * R z y) →
  (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
    R z x * C i z - C i z * R z x) →
  (∀ᵐ z ∂volume.restrict W, ∀ n i,
    C i z + (∑ k, M z k i • R z (B n z k)) = Bc i z ∧
    C i z + (∑ k, M z k i • R z (A n z k)) = Ac n i z) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset, ∀ i,
    mat n i z = ρ (∑ k, M z k i • R z (c n • Z n z k))) →
  ∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 → ∀ l : Fin 4,
    matrixRead (T n (α z) (fun _ => t • L (EuclideanSpace.single l (1 : ℝ)))) =
      ρ (c n • (-((fderiv ℝ (P₀ n) z (EuclideanSpace.single l (1 : ℝ)) +
        Bc l z * P₀ n z - P₀ n z * Ac n l z) * star (P₀ n z)))) := by
  intro W Vset hW hV hsub Yend st π₀ R J aBase dIdx j s g' qOrig ε₀ hheight hR
    χ enc g Q q V G W₀ V₀ P₀ D B A Z M C Bc Ac c ρ H T matrixRead α t L mat
    hgauge hψ hs hmul hderiv hcoeff hmat
  have hq : ∀ n, ∀ z ∈ W, q n z = Q n (χ n z).1 := by
    intro n z hz
    exact congrArg (qOrig (dIdx n)) (hheight n z hz).symm
  exact (one_shifted_frame_reads_the_third_coefficient_in_the_same_gauge
    W Vset hW hV hsub χ R J g Q ε₀ q hq hR
    D B A Z M C Bc Ac c ρ mat hgauge hψ hs hmul hderiv hcoeff hmat).1

private theorem checkedExpected :
  ∀ (W Vset : Set E₄), IsOpen W → MeasurableSet Vset → Vset ⊆ W →
  ∀ (Yend : Type) (st : Yend → EuclideanSpace ℝ (Fin 3))
    (π₀ : ℕ → E₄ → ℝ × Yend) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (aBase : ℕ) (dIdx j : ℕ → ℕ) (s : E₄ → ℝ)
    (g' : ℕ × ℕ → E₄ → ℍᵣ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
  (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
  (∀ z ∈ W, R z 1 = 1) →
  let χ := fun n z => ((π₀ n z).1, st (π₀ n z).2)
  let enc := fun p : ℝ × Yend => J.symm (p.1, st p.2)
  let g := fun n => g' (aBase, dIdx n)
  let Q := fun n => qOrig (dIdx n)
  let q := fun n z => qOrig (dIdx n) (s z + (j n : ℝ) - 3)
  let V := fun n (p : F₃) => (1 - Q n p.1) • (ε₀ • g n (J.symm p)) + Q n p.1 • (1 : ℍᵣ)
  let G := fun n p => ‖V n p‖⁻¹ • V n p
  let W₀ := fun n z => ε₀ • R z (g' (aBase, dIdx n) (enc (π₀ n z)))
  let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : ℍᵣ)
  let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
  ∀ (D : ℕ → E₄ → Fin 4 → F₃) (B A Z : ℕ → E₄ → Fin 4 → ℍᵣ)
    (M : E₄ → Matrix (Fin 4) (Fin 4) ℝ) (C Bc : Fin 4 → E₄ → ℍᵣ)
    (Ac : ℕ → Fin 4 → E₄ → ℍᵣ)
    (c : ℕ → ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2)
    (H : Type u) (T : ℕ → E₄ → (E₄ → E₄) → H) (matrixRead : H → Matrix2)
    (α : E₄ → E₄) (t : ℝ) (L : E₄ ≃L[ℝ] E₄),
  let mat := fun n (l : Fin 4) z =>
    matrixRead (T n (α z) (fun _ => t • L (EuclideanSpace.single l (1 : ℝ))))
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    let p := χ n z
    DifferentiableAt ℝ (G n) p ∧
    (∀ k, fderiv ℝ (G n) p (D n z k) + B n z k * G n p -
      G n p * A n z k + Z n z k * G n p = 0)) →
  (∀ n, ∀ z ∈ W,
    let ψ := J.symm ∘ χ n
    ContDiffAt ℝ 1 ψ z ∧
    fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
    ∀ i, fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M z k i • J.symm (D n z k)) →
  ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearEquiv.toContinuousLinearMap) W →
  (∀ z ∈ W, ∀ x y, R z (x * y) = R z x * R z y) →
  (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
    R z x * C i z - C i z * R z x) →
  (∀ᵐ z ∂volume.restrict W, ∀ n i,
    C i z + (∑ k, M z k i • R z (B n z k)) = Bc i z ∧
    C i z + (∑ k, M z k i • R z (A n z k)) = Ac n i z) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset, ∀ i,
    mat n i z = ρ (∑ k, M z k i • R z (c n • Z n z k))) →
  ∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 → ∀ l : Fin 4,
    matrixRead (T n (α z) (fun _ => t • L (EuclideanSpace.single l (1 : ℝ)))) =
      ρ (c n • (-((fderiv ℝ (P₀ n) z (EuclideanSpace.single l (1 : ℝ)) +
        Bc l z * P₀ n z - P₀ n z * Ac n l z) * star (P₀ n z)))) := the_height_ramp_and_its_one_scaled_matrix_observation_agree.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheHeightRampAndItsOneScaledMatrixObservationAgree
