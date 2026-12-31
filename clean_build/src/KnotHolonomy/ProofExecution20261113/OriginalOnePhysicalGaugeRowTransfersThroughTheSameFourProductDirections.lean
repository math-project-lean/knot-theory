import KnotHolonomy.ProofExecution20261113.OriginalTheInverseFrameProbeAndItsLiteralDerivativeRecoverAllFourTestRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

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

open Filter
open scoped _root_.Topology Matrix Classical

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "Q" => Quaternion ℝ

open private recover_row from
  KnotHolonomy.ProofExecution20261113.OriginalTheInverseFrameProbeAndItsLiteralDerivativeRecoverAllFourTestRows
open private gram_inverse reconstruct_rows from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeRowTransfersThroughTheSameFourProductDirections

-- The additional connection is on the left of the physical gauge.
-- Transport that product with the very same multiplicative isometry
-- and the same column that occurs in the derivative term.
private theorem add_left_product
    (R : Q ≃ₗᵢ[ℝ] Q)
    (hmul : ∀ x y, R (x * y) = R x * R y)
    (m : Fin 4 → ℝ) (d Z : Fin 4 → Q)
    (u v dc Zc : Q)
    (hu : R u = v)
    (hd : (∑ k, m k • R (d k)) = dc)
    (hZ : (∑ k, m k • R (Z k)) = Zc) :
    dc + Zc * v = ∑ k, m k • R (d k + Z k * u) := by
  rw [← hd, ← hZ, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_add, hmul, hu, smul_add, smul_mul_assoc]

-- Work with the derivative at p, before expanding any of the four
-- columns. In particular no inverse for the chart is needed here.
private theorem read_product_window
    (G : F₃ → Q) (p : F₃) (hG : DifferentiableAt ℝ G p)
    (D : Fin 4 → F₃) (B A Z : Fin 4 → Q)
    (χ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (z : E₄)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q)
    (hp : χ z = p)
    (hχ : DifferentiableAt ℝ χ z)
    (hR : DifferentiableAt ℝ
      (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (hmul : ∀ x y, R z (x * y) = R z x * R z y)
    (hcol : ∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
      R z x * C i - C i * R z x)
    (hD : ∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D k)
    (hcoeff : ∀ i, C i + (∑ k, M k i • R z (B k)) = Bc i ∧
      C i + (∑ k, M k i • R z (A k)) = Ac i ∧
      (∑ k, M k i • R z (Z k)) = Zc i) :
    let Y := fun w => R w (G (χ w))
    DifferentiableAt ℝ Y z ∧
    ∀ i, fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i * Y z - Y z * Ac i + Zc i * Y z =
      ∑ k, M k i • R z (fderiv ℝ G p (D k) + B k * G p - G p * A k + Z k * G p) := by
  intro Y
  let T := fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap
  let v := fun w => G (χ w)
  have hT : DifferentiableAt ℝ T z := hR
  have hdG : HasFDerivAt G (fderiv ℝ G p) (χ z) := by
    rw [hp]
    exact hG.hasFDerivAt
  have hd : HasFDerivAt v ((fderiv ℝ G p).comp (fderiv ℝ χ z)) z :=
    hdG.comp z hχ.hasFDerivAt
  have hv : v z = G p := congrArg G hp
  have hy : R z (G p) = Y z := congrArg (R z) hv.symm
  refine ⟨hT.clm_apply hd.differentiableAt, ?_⟩
  intro i
  obtain ⟨hB, hA, hZ⟩ := hcoeff i
  have hbase := recover_row R T (fun _ _ => rfl) χ v Y z
    (EuclideanSpace.single i (1 : ℝ)) (fderiv ℝ G p) D (fun k => M k i)
    B A (C i) (Bc i) (Ac i) hT hmul (fun x => hcol x i)
    (fun _ => rfl) hd (hD i) hB hA
  rw [hv] at hbase
  exact add_left_product (R z) hmul (fun k => M k i)
    (fun k => fderiv ℝ G p (D k) + B k * G p - G p * A k)
    Z (G p) (Y z)
    (fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) + Bc i * Y z - Y z * Ac i)
    (Zc i) hy hbase hZ

-- The forward implication, from physical zero to window zero, is
-- independent of every metric and rank hypothesis.
private theorem window_zero
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Q ≃ₗᵢ[ℝ] Q) (q H : Fin 4 → Q)
    (hread : ∀ i, H i = ∑ k, M k i • R (q k))
    (hq : ∀ k, q k = 0) :
    ∀ i, H i = 0 := by
  intro i
  rw [hread i]
  exact Finset.sum_eq_zero fun k _ => by rw [hq k, map_zero, smul_zero]

-- Only the original window needs a right inverse. Recover every
-- transformed quaternion first and then undo the isometry pointwise.
private theorem physical_zero
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Q ≃ₗᵢ[ℝ] Q) (q H : Fin 4 → Q)
    (hread : ∀ i, H i = ∑ k, M k i • R (q k))
    (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ)
    (ht : 0 < t) (hgram : Mᵀ * M = (t ^ 2) • g) (hinv : h * g = 1)
    (hH : ∀ i, H i = 0) :
    ∀ k, q k = 0 := by
  let J := (t ^ 2)⁻¹ • (h * Mᵀ)
  have hright : M * J = 1 := (gram_inverse t ht M g h hgram hinv).2
  have hreconstruct := reconstruct_rows M J hright (fun k => R (q k)) H hread
  intro k
  apply R.injective
  calc
    R (q k) = ∑ i, J i k • H i := hreconstruct k
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hH i, smul_zero]
    _ = R 0 := (map_zero R).symm

-- Right multiplication by the conjugate recovers the coefficient
-- itself, with the sign fixed by the original residual.
private theorem read_unit_coefficient
    (d u Z : Q) (h : d + Z * u = 0) (hu : ‖u‖ = 1) :
    -(d * star u) = Z := by
  have hstar : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu,
      one_mul, Quaternion.coe_one]
  have hd : d = -(Z * u) := eq_neg_of_add_eq_zero_left h
  rw [hd, neg_mul, neg_neg, mul_assoc, hstar, mul_one]

theorem one_physical_gauge_row_transfers_through_the_same_four_product_directions :
  ∀ (G : F₃ → Q) (p : F₃), DifferentiableAt ℝ G p →
  ∀ (D : Fin 4 → F₃) (B A Z : Fin 4 → Q),
  let q := fun k => fderiv ℝ G p (D k) + B k * G p - G p * A k + Z k * G p
  ∀ (χ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (z : E₄)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
  χ z = p →
  DifferentiableAt ℝ χ z →
  DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z →
  (∀ x y, R z (x * y) = R z x * R z y) →
  (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
    R z x * C i - C i * R z x) →
  (∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D k) →
  (∀ i, C i + (∑ k, M k i • R z (B k)) = Bc i ∧
    C i + (∑ k, M k i • R z (A k)) = Ac i ∧
    (∑ k, M k i • R z (Z k)) = Zc i) →
  let Y := fun w => R w (G (χ w))
  let H := fun i => fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
    Bc i * Y z - Y z * Ac i + Zc i * Y z
  DifferentiableAt ℝ Y z ∧
  (∀ i, H i = ∑ k, M k i • R z (q k)) ∧
  (∀ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
    0 < t → Mᵀ * M = (t ^ 2) • g → h * g = 1 →
    ((∀ i, H i = 0) ↔ ∀ k, q k = 0)) ∧
  ((∀ k, q k = 0) → ‖Y z‖ = 1 →
    ∀ i, -((fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i * Y z - Y z * Ac i) * star (Y z)) = Zc i) := by
  intro G p hG D B A Z q
    χ R z M C Bc Ac Zc hp hχ hR hmul hcol hD hcoeff Y H
  have hread : DifferentiableAt ℝ Y z ∧
      (∀ i, H i = ∑ k, M k i • R z (q k)) :=
    read_product_window G p hG D B A Z χ R z M C Bc Ac Zc hp hχ hR hmul hcol hD hcoeff
  have hforward := window_zero M (R z) q H hread.2
  refine ⟨hread.1, hread.2, ?_, ?_⟩
  · intro t g h ht hgram hinv
    exact ⟨physical_zero M (R z) q H hread.2 t g h ht hgram hinv, hforward⟩
  · intro hq hu i
    exact read_unit_coefficient
      (fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) + Bc i * Y z - Y z * Ac i)
      (Y z) (Zc i) (hforward hq i) hu

private theorem checkedExpected :
  ∀ (G : F₃ → Q) (p : F₃), DifferentiableAt ℝ G p →
  ∀ (D : Fin 4 → F₃) (B A Z : Fin 4 → Q),
  let q := fun k => fderiv ℝ G p (D k) + B k * G p - G p * A k + Z k * G p
  ∀ (χ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (z : E₄)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
  χ z = p →
  DifferentiableAt ℝ χ z →
  DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z →
  (∀ x y, R z (x * y) = R z x * R z y) →
  (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
    R z x * C i - C i * R z x) →
  (∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D k) →
  (∀ i, C i + (∑ k, M k i • R z (B k)) = Bc i ∧
    C i + (∑ k, M k i • R z (A k)) = Ac i ∧
    (∑ k, M k i • R z (Z k)) = Zc i) →
  let Y := fun w => R w (G (χ w))
  let H := fun i => fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
    Bc i * Y z - Y z * Ac i + Zc i * Y z
  DifferentiableAt ℝ Y z ∧
  (∀ i, H i = ∑ k, M k i • R z (q k)) ∧
  (∀ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
    0 < t → Mᵀ * M = (t ^ 2) • g → h * g = 1 →
    ((∀ i, H i = 0) ↔ ∀ k, q k = 0)) ∧
  ((∀ k, q k = 0) → ‖Y z‖ = 1 →
    ∀ i, -((fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i * Y z - Y z * Ac i) * star (Y z)) = Zc i) := one_physical_gauge_row_transfers_through_the_same_four_product_directions

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeRowTransfersThroughTheSameFourProductDirections
