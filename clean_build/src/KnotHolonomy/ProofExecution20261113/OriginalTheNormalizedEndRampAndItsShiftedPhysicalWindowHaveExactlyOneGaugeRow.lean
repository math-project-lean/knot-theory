import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeRowTransfersThroughTheSameFourProductDirections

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
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise Classical

local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeRowTransfersThroughTheSameFourProductDirections

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedEndRampAndItsShiftedPhysicalWindowHaveExactlyOneGaugeRow

-- First identify the two numerators. This step is pointwise, and
-- normalizing by the inverse norm also works at a zero numerator.
private theorem ramp_in_frame
    (R : ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (hR : R 1 = 1)
    (x : ℍᵣ) (η a : ℝ) :
    let v := (1 - a) • (η • x) + a • (1 : ℍᵣ)
    let u := (1 - a) • (η • R x) + a • (1 : ℍᵣ)
    ‖u‖ = ‖v‖ ∧ ‖u‖⁻¹ • u = R (‖v‖⁻¹ • v) := by
  intro v u
  have huv : u = R v := by
    dsimp only [u, v]
    simp only [map_add, map_smul, hR]
  have hn : ‖u‖ = ‖v‖ := by rw [huv, R.norm_map]
  exact ⟨hn, by rw [map_smul, hn, huv]⟩

-- Pull the derivative columns back to the actual product coordinates.
-- Only the linear identity and the four columns are used here.
private theorem product_columns
    (χ : E₄ → F₃) (J : E₄ ≃L[ℝ] F₃) (z : E₄)
    (D : Fin 4 → F₃) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hcomp : fderiv ℝ (J.symm ∘ χ) z =
      J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z))
    (hcol : ∀ i, fderiv ℝ (J.symm ∘ χ) z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M k i • J.symm (D k)) :
    ∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D k := by
  intro i
  have h := hcol i
  rw [hcomp] at h
  apply J.symm.injective
  rw [map_sum]
  simp only [map_smul]
  exact h

-- The gauge is differentiated in product coordinates only once.
-- Transfer its genuine neighbourhood germ before recovering the
-- quaternionic coefficient and applying an arbitrary scaled reading.
private theorem read_germ
    (P Y : E₄ → ℍᵣ) (z : E₄) (he : P =ᶠ[𝓝 z] Y)
    (Bc Ac Zc : Fin 4 → ℍᵣ)
    (hY : DifferentiableAt ℝ Y z)
    (hread : ‖Y z‖ = 1 → ∀ i,
      -((fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
        Bc i * Y z - Y z * Ac i) * star (Y z)) = Zc i) :
    DifferentiableAt ℝ P z ∧
    (‖P z‖ = 1 →
      (∀ i, -((fderiv ℝ P z (EuclideanSpace.single i (1 : ℝ)) +
        Bc i * P z - P z * Ac i) * star (P z)) = Zc i) ∧
      ∀ (c : ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : Fin 4 → Matrix2),
        (∀ i, mat i = ρ (c • Zc i)) → ∀ i,
        mat i = ρ (c • (-((fderiv ℝ P z (EuclideanSpace.single i (1 : ℝ)) +
          Bc i * P z - P z * Ac i) * star (P z))))) := by
  have hz : P z = Y z := he.eq_of_nhds
  have hd : fderiv ℝ P z = fderiv ℝ Y z := he.fderiv_eq
  refine ⟨(he.differentiableAt_iff (𝕜 := ℝ)).mpr hY, ?_⟩
  intro hu
  have hr : ∀ i, -((fderiv ℝ P z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i * P z - P z * Ac i) * star (P z)) = Zc i := by
    rw [hz] at hu
    rw [hd, hz]
    exact hread hu
  refine ⟨hr, ?_⟩
  intro c ρ mat hmat i
  rw [hr i]
  exact hmat i

theorem the_normalized_end_ramp_and_its_shifted_physical_window_have_exactly_one_gauge_row :
  ∀ (W : Set E₄), IsOpen W →
  ∀ (χ : E₄ → F₃) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (g : E₄ → ℍᵣ) (Q : ℝ → ℝ) (η : ℝ) (q : E₄ → ℝ),
  (∀ z ∈ W, q z = Q (χ z).1) →
  (∀ z ∈ W, R z 1 = 1) →
  let V := fun p : F₃ => (1 - Q p.1) • (η • g (J.symm p)) + Q p.1 • (1 : ℍᵣ)
  let G := fun p => ‖V p‖⁻¹ • V p
  let W₀ := fun z => η • R z (g (J.symm (χ z)))
  let V₀ := fun z => (1 - q z) • W₀ z + q z • (1 : ℍᵣ)
  let P₀ := fun z => ‖V₀ z‖⁻¹ • V₀ z
  ∀ z ∈ W,
  let p := χ z
  P₀ =ᶠ[𝓝 z] (fun w => R w (G (χ w))) ∧
  ‖V₀ z‖ = ‖V p‖ ∧
  ∀ (D : Fin 4 → F₃) (B A Z : Fin 4 → ℍᵣ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (C Bc Ac Zc : Fin 4 → ℍᵣ),
  DifferentiableAt ℝ G p →
  (∀ k, fderiv ℝ G p (D k) + B k * G p - G p * A k + Z k * G p = 0) →
  DifferentiableAt ℝ χ z →
  DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z →
  (∀ x y, R z (x * y) = R z x * R z y) →
  (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
    R z x * C i - C i * R z x) →
  fderiv ℝ (J.symm ∘ χ) z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) →
  (∀ i, fderiv ℝ (J.symm ∘ χ) z (EuclideanSpace.single i (1 : ℝ)) =
    ∑ k, M k i • J.symm (D k)) →
  (∀ i, C i + (∑ k, M k i • R z (B k)) = Bc i ∧
    C i + (∑ k, M k i • R z (A k)) = Ac i ∧
    (∑ k, M k i • R z (Z k)) = Zc i) →
  DifferentiableAt ℝ P₀ z ∧
  (‖P₀ z‖ = 1 →
    (∀ i, -((fderiv ℝ P₀ z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i * P₀ z - P₀ z * Ac i) * star (P₀ z)) = Zc i) ∧
    ∀ (c : ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : Fin 4 → Matrix2),
      (∀ i, mat i = ρ (c • Zc i)) → ∀ i,
      mat i = ρ (c • (-((fderiv ℝ P₀ z (EuclideanSpace.single i (1 : ℝ)) +
        Bc i * P₀ z - P₀ z * Ac i) * star (P₀ z))))) := by
  intro W hW χ R J g Q η q hq hR V G W₀ V₀ P₀ z hz p
  have hwindow : ∀ w ∈ W, ‖V₀ w‖ = ‖V (χ w)‖ ∧ P₀ w = R w (G (χ w)) := by
    intro w hw
    dsimp only [P₀, V₀, W₀, G, V]
    rw [hq w hw]
    exact ramp_in_frame (R w) (hR w hw) (g (J.symm (χ w))) η (Q (χ w).1)
  have he : P₀ =ᶠ[𝓝 z] (fun w => R w (G (χ w))) := by
    filter_upwards [hW.mem_nhds hz] with w hw
    exact (hwindow w hw).2
  refine ⟨he, (hwindow z hz).1, ?_⟩
  intro D B A Z M C Bc Ac Zc hG hzero hχ hT hmul hderiv hcomp hcol hcoeff
  have hD := product_columns χ J z D M hcomp hcol
  have htransfer := one_physical_gauge_row_transfers_through_the_same_four_product_directions
    G p hG D B A Z χ R z M C Bc Ac Zc rfl hχ hT hmul hderiv hD hcoeff
  exact read_germ P₀ (fun w => R w (G (χ w))) z he Bc Ac Zc
    htransfer.1 (htransfer.2.2.2 hzero)

private theorem checkedExpected :
  ∀ (W : Set E₄), IsOpen W →
  ∀ (χ : E₄ → F₃) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (g : E₄ → ℍᵣ) (Q : ℝ → ℝ) (η : ℝ) (q : E₄ → ℝ),
  (∀ z ∈ W, q z = Q (χ z).1) →
  (∀ z ∈ W, R z 1 = 1) →
  let V := fun p : F₃ => (1 - Q p.1) • (η • g (J.symm p)) + Q p.1 • (1 : ℍᵣ)
  let G := fun p => ‖V p‖⁻¹ • V p
  let W₀ := fun z => η • R z (g (J.symm (χ z)))
  let V₀ := fun z => (1 - q z) • W₀ z + q z • (1 : ℍᵣ)
  let P₀ := fun z => ‖V₀ z‖⁻¹ • V₀ z
  ∀ z ∈ W,
  let p := χ z
  P₀ =ᶠ[𝓝 z] (fun w => R w (G (χ w))) ∧
  ‖V₀ z‖ = ‖V p‖ ∧
  ∀ (D : Fin 4 → F₃) (B A Z : Fin 4 → ℍᵣ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (C Bc Ac Zc : Fin 4 → ℍᵣ),
  DifferentiableAt ℝ G p →
  (∀ k, fderiv ℝ G p (D k) + B k * G p - G p * A k + Z k * G p = 0) →
  DifferentiableAt ℝ χ z →
  DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z →
  (∀ x y, R z (x * y) = R z x * R z y) →
  (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
    R z x * C i - C i * R z x) →
  fderiv ℝ (J.symm ∘ χ) z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) →
  (∀ i, fderiv ℝ (J.symm ∘ χ) z (EuclideanSpace.single i (1 : ℝ)) =
    ∑ k, M k i • J.symm (D k)) →
  (∀ i, C i + (∑ k, M k i • R z (B k)) = Bc i ∧
    C i + (∑ k, M k i • R z (A k)) = Ac i ∧
    (∑ k, M k i • R z (Z k)) = Zc i) →
  DifferentiableAt ℝ P₀ z ∧
  (‖P₀ z‖ = 1 →
    (∀ i, -((fderiv ℝ P₀ z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i * P₀ z - P₀ z * Ac i) * star (P₀ z)) = Zc i) ∧
    ∀ (c : ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : Fin 4 → Matrix2),
      (∀ i, mat i = ρ (c • Zc i)) → ∀ i,
      mat i = ρ (c • (-((fderiv ℝ P₀ z (EuclideanSpace.single i (1 : ℝ)) +
        Bc i * P₀ z - P₀ z * Ac i) * star (P₀ z))))) := the_normalized_end_ramp_and_its_shifted_physical_window_have_exactly_one_gauge_row

end KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedEndRampAndItsShiftedPhysicalWindowHaveExactlyOneGaugeRow
