import KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedRampSuppliesAllFourScaledPhysicalMatrixReads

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

open KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedRampSuppliesAllFourScaledPhysicalMatrixReads

namespace KnotHolonomy.ProofExecution20261113.OriginalOneShiftedFrameReadsTheThirdCoefficientInTheSameGauge

private theorem recoverChart
    (J : E₄ ≃L[ℝ] F₃) (χ : E₄ → F₃) (z : E₄)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → F₃)
    (hs : ContDiffAt ℝ 1 (J.symm ∘ χ) z)
    (hd : fderiv ℝ (J.symm ∘ χ) z =
      J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z))
    (hc : ∀ i, fderiv ℝ (J.symm ∘ χ) z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M k i • J.symm (D k)) :
    DifferentiableAt ℝ χ z ∧
      ∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D k := by
  constructor
  · have he : J.toContinuousLinearMap ∘ (J.symm ∘ χ) = χ := by
      funext w
      exact J.apply_symm_apply (χ w)
    have h := J.toContinuousLinearMap.differentiableAt.comp z hs.differentiableAt_one
    rw [he] at h
    exact h
  · intro i
    apply J.symm.injective
    have hi := hc i
    rw [hd] at hi
    rw [map_sum]
    simp only [map_smul]
    exact hi

private theorem extractScale
    (R : ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (c : ℝ) (m : Fin 4 → ℝ) (Z : Fin 4 → ℍᵣ) :
    (∑ k, m k • R (c • Z k)) = c • (∑ k, m k • R (Z k)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_smul, smul_comm (m k) c]

theorem one_shifted_frame_reads_the_third_coefficient_in_the_same_gauge :
  ∀ (W Vset : Set E₄), IsOpen W → MeasurableSet Vset → Vset ⊆ W →
  ∀ (χ : ℕ → E₄ → F₃) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (g : ℕ → E₄ → ℍᵣ) (Q : ℕ → ℝ → ℝ) (η : ℝ) (q : ℕ → E₄ → ℝ),
  (∀ n, ∀ z ∈ W, q n z = Q n (χ n z).1) →
  (∀ z ∈ W, R z 1 = 1) →
  let V := fun n (p : F₃) => (1 - Q n p.1) • (η • g n (J.symm p)) + Q n p.1 • (1 : ℍᵣ)
  let G := fun n p => ‖V n p‖⁻¹ • V n p
  let W₀ := fun n z => η • R z (g n (J.symm (χ n z)))
  let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : ℍᵣ)
  let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
  ∀ (D : ℕ → E₄ → Fin 4 → F₃) (B A Z : ℕ → E₄ → Fin 4 → ℍᵣ)
    (M : E₄ → Matrix (Fin 4) (Fin 4) ℝ) (C Bc : Fin 4 → E₄ → ℍᵣ)
    (Ac : ℕ → Fin 4 → E₄ → ℍᵣ)
    (c : ℕ → ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : ℕ → Fin 4 → E₄ → Matrix2),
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
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 → ∀ i,
    mat n i z = ρ (c n • (-((fderiv ℝ (P₀ n) z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i z * P₀ n z - P₀ n z * Ac n i z) * star (P₀ n z))))) ∧
  ∀ n, ∀ z ∈ W, DifferentiableAt ℝ (χ n) z ∧
    ∀ i, fderiv ℝ (χ n) z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M z k i • D n z k := by
  intro W Vset hW hV hsub χ R J g Q η q hq hR V G W₀ V₀ P₀
    D B A Z M C Bc Ac c ρ mat hgauge hψ hs hmul hderiv hcoeff hmat
  have hchart : ∀ n, ∀ z ∈ W, DifferentiableAt ℝ (χ n) z ∧
      ∀ i, fderiv ℝ (χ n) z (EuclideanSpace.single i (1 : ℝ)) =
        ∑ k, M z k i • D n z k := by
    intro n z hz
    obtain ⟨hr, hd, hc⟩ := hψ n z hz
    exact recoverChart J (χ n) z (M z) (D n z) hr hd hc
  refine ⟨?_, hchart⟩
  let Zc := fun n i z => ∑ k, M z k i • R z (Z n z k)
  refine the_same_shifted_ramp_supplies_all_four_scaled_physical_matrix_reads
    W Vset hW hV hsub χ R J g Q η q hq hR
    D B A Z M C Bc Ac Zc c ρ mat hgauge ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) hV] with z hz
    have hw := hsub hz
    exact ⟨(hchart n z hw).1,
      (contDiffAt_infty.mp (hs.contDiffAt (hW.mem_nhds hw)) 1).differentiableAt_one,
      hmul z hw, hderiv z hw, (hψ n z hw).2.1, (hψ n z hw).2.2⟩
  · intro n
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hcoeff] with z hz
    intro i
    exact ⟨(hz n i).1, (hz n i).2, rfl⟩
  · intro n
    filter_upwards [hmat n] with z hz
    intro i
    exact (hz i).trans (congrArg ρ
      (extractScale (R z) (c n) (fun k => M z k i) (Z n z)))

private theorem checkedExpected :
  ∀ (W Vset : Set E₄), IsOpen W → MeasurableSet Vset → Vset ⊆ W →
  ∀ (χ : ℕ → E₄ → F₃) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (g : ℕ → E₄ → ℍᵣ) (Q : ℕ → ℝ → ℝ) (η : ℝ) (q : ℕ → E₄ → ℝ),
  (∀ n, ∀ z ∈ W, q n z = Q n (χ n z).1) →
  (∀ z ∈ W, R z 1 = 1) →
  let V := fun n (p : F₃) => (1 - Q n p.1) • (η • g n (J.symm p)) + Q n p.1 • (1 : ℍᵣ)
  let G := fun n p => ‖V n p‖⁻¹ • V n p
  let W₀ := fun n z => η • R z (g n (J.symm (χ n z)))
  let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : ℍᵣ)
  let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
  ∀ (D : ℕ → E₄ → Fin 4 → F₃) (B A Z : ℕ → E₄ → Fin 4 → ℍᵣ)
    (M : E₄ → Matrix (Fin 4) (Fin 4) ℝ) (C Bc : Fin 4 → E₄ → ℍᵣ)
    (Ac : ℕ → Fin 4 → E₄ → ℍᵣ)
    (c : ℕ → ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : ℕ → Fin 4 → E₄ → Matrix2),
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
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 → ∀ i,
    mat n i z = ρ (c n • (-((fderiv ℝ (P₀ n) z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i z * P₀ n z - P₀ n z * Ac n i z) * star (P₀ n z))))) ∧
  ∀ n, ∀ z ∈ W, DifferentiableAt ℝ (χ n) z ∧
    ∀ i, fderiv ℝ (χ n) z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M z k i • D n z k := one_shifted_frame_reads_the_third_coefficient_in_the_same_gauge

end KnotHolonomy.ProofExecution20261113.OriginalOneShiftedFrameReadsTheThirdCoefficientInTheSameGauge
