import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Matrix.Normed

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Function
open scoped _root_.Topology ContDiff Classical Matrix.Norms.Elementwise

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "Q" => Quaternion ℝ
local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℂ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheStrongPhysicalMatrixReadsTheSameDifferentiableGauge

private theorem read_through_chart
    (G : F₃ → Q) (ψ : E₄ → F₃) (z : E₄)
    (hψ : ContDiffAt ℝ 1 ψ z) (hi : (fderiv ℝ ψ z).IsInvertible)
    (hp : ContDiffAt ℝ 1 (G ∘ ψ) z) :
    ContDiffAt ℝ 1 G (ψ z) := by
  obtain ⟨A, hA⟩ := hi
  have hd : HasFDerivAt ψ (A : E₄ →L[ℝ] F₃) z := by
    rw [hA]
    exact (hψ.differentiableAt one_ne_zero).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  let e := hψ.toOpenPartialHomeomorph ψ hd hn
  have ht : ψ z ∈ e.target := hψ.image_mem_toOpenPartialHomeomorph_target hd hn
  have hs : e.symm (ψ z) = z := e.left_inv (hψ.mem_toOpenPartialHomeomorph_source hd hn)
  have hinv : ContDiffAt ℝ 1 e.symm (ψ z) := hψ.to_localInverse hd hn
  have hp' : ContDiffAt ℝ 1 (G ∘ ψ) (e.symm (ψ z)) := by
    rw [hs]
    exact hp
  apply (hp'.comp (ψ z) hinv).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  exact congrArg G (e.right_inv hy).symm

private theorem remove_rotation
    (G : F₃ → Q) (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (z : E₄)
    (hR : ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (hY : ContDiffAt ℝ 1 (fun w => R w (G (ψ w))) z) :
    ContDiffAt ℝ 1 (G ∘ ψ) z := by
  let L := fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap
  have hi : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (L z) :=
    contDiffAt_map_inverse (R z).toContinuousLinearEquiv
  have hv : ContDiffAt ℝ 1 (fun w => (L w).inverse) z := hi.comp z hR
  apply (hv.clm_apply hY).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro w
  have hw : (L w).IsInvertible := ⟨(R w).toContinuousLinearEquiv, rfl⟩
  exact (hw.inverse_apply_self (G (ψ w))).symm

private theorem matrix_reading
    (ρ : Q →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Q)
    (hleft : ∀ x, φ (ρ x) = x)
    (Y : E₄ → Matrix2) (Y₀ : E₄ → Q) (z : E₄)
    (hY : ContDiffAt ℝ 1 Y z) (he : Y =ᶠ[𝓝 z] (ρ ∘ Y₀)) :
    ContDiffAt ℝ 1 Y₀ z ∧
      fderiv ℝ Y z = ρ.comp (fderiv ℝ Y₀ z) := by
  have h₀ : ContDiffAt ℝ 1 Y₀ z := by
    have hc : ContDiffAt ℝ 1 (φ ∘ Y) z := φ.contDiff.contDiffAt.comp z hY
    apply hc.congr_of_eventuallyEq
    filter_upwards [he] with w hw
    change Y₀ w = φ (Y w)
    rw [hw]
    exact (hleft (Y₀ w)).symm
  have hd : HasFDerivAt (ρ ∘ Y₀) (ρ.comp (fderiv ℝ Y₀ z)) z :=
    ρ.hasFDerivAt.comp z (h₀.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨h₀, ?_⟩
  exact Eq.trans (show fderiv ℝ Y z = fderiv ℝ (ρ ∘ Y₀) z from he.fderiv_eq) hd.fderiv

theorem the_strong_physical_matrix_reads_the_same_differentiable_gauge :
  ∀ (ρ : Q →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Q),
    (∀ x, φ (ρ x) = x) →
    (∀ x y, ρ (x * y) = ρ x * ρ y) →
    ∀ (G : F₃ → Q) (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q)
      (Y : E₄ → Matrix2) (z : E₄),
      ContDiffAt ℝ 1 ψ z →
      (fderiv ℝ ψ z).IsInvertible →
      ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z →
      ContDiffAt ℝ 1 Y z →
      (∀ᶠ w in 𝓝 z, Y w = ρ (R w (G (ψ w)))) →
      let Y₀ := fun w => R w (G (ψ w))
      ContDiffAt ℝ 1 G (ψ z) ∧ ContDiffAt ℝ 1 Y₀ z ∧
      ∀ Bc Ac Zc : Fin 4 → Q,
        ((∀ i, fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
            ρ (Bc i) * Y z - Y z * ρ (Ac i) + ρ (Zc i) * Y z = 0) ↔
          ∀ i, fderiv ℝ Y₀ z (EuclideanSpace.single i (1 : ℝ)) +
            Bc i * Y₀ z - Y₀ z * Ac i + Zc i * Y₀ z = 0) := by
  intro ρ φ hleft hmul G ψ R Y z hψ hi hR hY he Y₀
  have hrep : Y =ᶠ[𝓝 z] (ρ ∘ Y₀) := he
  obtain ⟨h₀, hd⟩ := matrix_reading ρ φ hleft Y Y₀ z hY hrep
  have hp := remove_rotation G ψ R z hR h₀
  refine ⟨read_through_chart G ψ z hψ hi hp, h₀, ?_⟩
  intro Bc Ac Zc
  have hy : Y z = ρ (Y₀ z) := hrep.self_of_nhds
  have hrow (i : Fin 4) :
      fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
        ρ (Bc i) * Y z - Y z * ρ (Ac i) + ρ (Zc i) * Y z =
      ρ (fderiv ℝ Y₀ z (EuclideanSpace.single i (1 : ℝ)) +
        Bc i * Y₀ z - Y₀ z * Ac i + Zc i * Y₀ z) := by
    simp only [hd, hy, ContinuousLinearMap.comp_apply, map_add, map_sub, hmul]
  constructor
  · intro h i
    have hi' := h i
    rw [hrow i] at hi'
    have hp' := congrArg φ hi'
    rw [hleft, map_zero] at hp'
    exact hp'
  · intro h i
    rw [hrow i, h i, map_zero]

private theorem checkedExpected :
  ∀ (ρ : Q →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Q),
    (∀ x, φ (ρ x) = x) →
    (∀ x y, ρ (x * y) = ρ x * ρ y) →
    ∀ (G : F₃ → Q) (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q)
      (Y : E₄ → Matrix2) (z : E₄),
      ContDiffAt ℝ 1 ψ z →
      (fderiv ℝ ψ z).IsInvertible →
      ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z →
      ContDiffAt ℝ 1 Y z →
      (∀ᶠ w in 𝓝 z, Y w = ρ (R w (G (ψ w)))) →
      let Y₀ := fun w => R w (G (ψ w))
      ContDiffAt ℝ 1 G (ψ z) ∧ ContDiffAt ℝ 1 Y₀ z ∧
      ∀ Bc Ac Zc : Fin 4 → Q,
        ((∀ i, fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
            ρ (Bc i) * Y z - Y z * ρ (Ac i) + ρ (Zc i) * Y z = 0) ↔
          ∀ i, fderiv ℝ Y₀ z (EuclideanSpace.single i (1 : ℝ)) +
            Bc i * Y₀ z - Y₀ z * Ac i + Zc i * Y₀ z = 0) := the_strong_physical_matrix_reads_the_same_differentiable_gauge

end KnotHolonomy.ProofExecution20261113.OriginalTheStrongPhysicalMatrixReadsTheSameDifferentiableGauge
