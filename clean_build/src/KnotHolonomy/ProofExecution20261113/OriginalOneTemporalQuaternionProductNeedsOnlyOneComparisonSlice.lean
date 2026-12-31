import KnotHolonomy.ProofExecution20261113.OriginalTheUnnormalizedQuaternionSeamKeepsTheOneCommonConnection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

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

open KnotHolonomy.ProofExecution20261113
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

open OriginalTheUnnormalizedQuaternionSeamKeepsTheOneCommonConnection
open private realConjugation conjugation_derivative overlap_row scaled_overlap from
  KnotHolonomy.ProofExecution20261113.OriginalTheUnnormalizedQuaternionSeamKeepsTheOneCommonConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTemporalQuaternionProductNeedsOnlyOneComparisonSlice

-- Moving the scalar onto each residual leaves both raw lengths unchanged.
-- There is no division by v, even on a degenerate comparison scale.
private theorem scaled_row_bound
    (l m r s : Q) (v : ℝ)
    (hl : ‖l‖ ≤ 2) (hm : ‖m‖ ≤ 2) :
    ‖v • (s * star l + m * star r)‖ ≤ 2 * (‖v • s‖ + ‖v • r‖) := by
  rw [scaled_overlap l m r s v]
  have hs : ‖(v • s) * star l‖ ≤ 2 * ‖v • s‖ := by
    calc
      ‖(v • s) * star l‖ = ‖v • s‖ * ‖l‖ := by
        rw [norm_mul, Quaternion.norm_star]
      _ ≤ ‖v • s‖ * 2 := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      _ = 2 * ‖v • s‖ := mul_comm _ _
  have hr : ‖m * star (v • r)‖ ≤ 2 * ‖v • r‖ := by
    rw [norm_mul, Quaternion.norm_star]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  calc
    ‖(v • s) * star l + m * star (v • r)‖ ≤
        ‖(v • s) * star l‖ + ‖m * star (v • r)‖ := norm_add_le _ _
    _ ≤ 2 * ‖v • s‖ + 2 * ‖v • r‖ := add_le_add hs hr
    _ = 2 * (‖v • s‖ + ‖v • r‖) := (mul_add _ _ _).symm

-- The second slot of the two mixed derivatives is C. The product
-- takes both exterior slots from B.
private theorem spatial_comparison (v : ℝ) :
    ∀ (B C : Fin 4 → E4 → Q) (L M : E4 → Q) (x : E4),
    let d := fun (i : Fin 4) (f : E4 → Q) (y : E4) =>
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    let D := fun (U' V' : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (y : E4) =>
      d i f y + U' i y * f y - f y * V' i y
    let T := fun z => M z * star (L z)
    DifferentiableAt ℝ L x → DifferentiableAt ℝ M x →
    ‖L x‖ ≤ 2 → ‖M x‖ ≤ 2 →
    (∀ i, (B i x).re = 0 ∧ (C i x).re = 0) →
    DifferentiableAt ℝ T x ∧
    ∀ i, D B B i T x = D B C i M x * star (L x) + M x * star (D B C i L x) ∧
      ‖v • D B B i T x‖ ≤ 2 * (‖v • D B C i M x‖ + ‖v • D B C i L x‖) := by
  intro B C L M x d D T hL hM hl hm hskew
  have hstar : DifferentiableAt ℝ (fun z => star (L z)) x :=
    (conjugation_derivative L x hL).differentiableAt
  refine ⟨hM.mul hstar, ?_⟩
  intro i
  obtain ⟨hB, hC⟩ := hskew i
  have heq :
      D B B i T x = D B C i M x * star (L x) + M x * star (D B C i L x) :=
    overlap_row B C L M i x hL hM hB hC (D B C i L x) (D B C i M x) rfl rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  exact scaled_row_bound (L x) (M x) (D B C i L x) (D B C i M x) v hl hm

-- Conjugation is real-linear. In the time variable the derivative is
-- a quaternion rather than a continuous linear map on the ambient chart.
private theorem conjugate_curve
    (l : ℝ → Q) (t : ℝ) (q : Q) (hl : HasDerivAt l q t) :
    HasDerivAt (fun u => star (l u)) (star q) t := by
  have h : HasFDerivAt realConjugation realConjugation (l t) :=
    realConjugation.hasFDerivAt
  exact h.comp_hasDerivAt t hl

-- A acts on the right in both raw equations. Reversing the order
-- under star puts the two contributions immediately next to one another.
private theorem cancel_temporal_connection
    (l m A r s : Q) (hA : A.re = 0) :
    (s + m * A) * star l + m * star (r + l * A) =
      s * star l + m * star r := by
  have hconj : star (r + l * A) = star r - A * star l := by
    rw [star_add, star_mul, Quaternion.star_eq_neg.mpr hA, neg_mul, sub_eq_add_neg]
  rw [hconj, add_mul, mul_sub, mul_assoc]
  abel

private theorem temporal_derivative
    (l m : ℝ → Q) (t : ℝ) (A r s : Q)
    (hA : A.re = 0)
    (hl : HasDerivAt l (r + l t * A) t)
    (hm : HasDerivAt m (s + m t * A) t) :
    HasDerivAt (fun u => m u * star (l u)) (s * star (l t) + m t * star r) t := by
  have hstar : HasDerivAt (fun u => star (l u)) (star (r + l t * A)) t :=
    conjugate_curve l t _ hl
  have hprod : HasDerivAt (fun u => m u * star (l u))
      ((s + m t * A) * star (l t) + m t * star (r + l t * A)) t :=
    hm.mul hstar
  rw [cancel_temporal_connection (l t) (m t) A r s hA] at hprod
  exact hprod

-- Record the actual derivative as well as the estimate. The derivative
-- of the unscaled product cannot in general be recovered by cancelling v.
private theorem temporal_row
    (l m : ℝ → Q) (t : ℝ) (A r s : Q) (v ε : ℝ)
    (hA : A.re = 0)
    (hl : HasDerivAt l (r + l t * A) t)
    (hm : HasDerivAt m (s + m t * A) t)
    (hl' : ‖l t‖ ≤ 2) (hm' : ‖m t‖ ≤ 2)
    (he : ‖v • r‖ + ‖v • s‖ ≤ ε) :
    let g := s * star (l t) + m t * star r
    HasDerivAt (fun u => m u * star (l u)) g t ∧ ‖v • g‖ ≤ 2 * ε := by
  intro g
  refine ⟨temporal_derivative l m t A r s hA hl hm, ?_⟩
  calc
    ‖v • g‖ ≤ 2 * (‖v • s‖ + ‖v • r‖) :=
      scaled_row_bound (l t) (m t) r s v hl' hm'
    _ = 2 * (‖v • r‖ + ‖v • s‖) := by rw [add_comm ‖v • s‖]
    _ ≤ 2 * ε := mul_le_mul_of_nonneg_left he (by norm_num)

-- The estimate uses the distance to the comparison time, not the
-- diameter of the closed window. The diameter itself exceeds one.
private theorem comparison_time_mem :
    (7 / 2 : ℝ) ∈ Set.Icc (11 / 4 : ℝ) (257 / 64) := by
  constructor <;> norm_num

private theorem distance_to_comparison_time
    (t : ℝ) (ht : t ∈ Set.Icc (11 / 4 : ℝ) (257 / 64)) :
    ‖t - 7 / 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨hlo, hhi⟩ := ht
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

-- Use the derivative on the convex set, which includes both boundary
-- times. This works on either side of the comparison time without
-- reversing the parametrization of one of the two subintervals.
private theorem scaled_curve_displacement
    (I : Set ℝ) (hI : Convex ℝ I)
    (W G : ℝ → Q) (v K : ℝ)
    (hder : ∀ u ∈ I, HasDerivAt W (G u) u)
    (hbound : ∀ u ∈ I, ‖v • G u‖ ≤ K)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    ‖v • (W t - W t₀)‖ ≤ K * ‖t - t₀‖ := by
  let F := fun u => v • W u
  let H := fun u => v • G u
  have hd : ∀ u ∈ I, HasDerivWithinAt F (H u) I u := by
    intro u hu
    have h : HasDerivAt F (H u) u := (hder u hu).const_smul v
    exact h.hasDerivWithinAt
  have hnorm : ∀ u ∈ I, ‖H u‖ ≤ K := hbound
  have hdiff : ‖F t - F t₀‖ ≤ K * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm ht₀ ht
  rw [smul_sub]
  exact hdiff

private theorem window_displacement
    (W G : ℝ → Q) (v ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ u ∈ Set.Icc (11 / 4 : ℝ) (257 / 64),
      HasDerivAt W (G u) u ∧ ‖v • G u‖ ≤ 2 * ε)
    (t : ℝ) (ht : t ∈ Set.Icc (11 / 4 : ℝ) (257 / 64)) :
    ‖v • (W t - W (7 / 2))‖ ≤ 2 * ε := by
  have hK : 0 ≤ 2 * ε := mul_nonneg (by norm_num) hε
  calc
    ‖v • (W t - W (7 / 2))‖ ≤ 2 * ε * ‖t - 7 / 2‖ :=
      scaled_curve_displacement (Set.Icc (11 / 4) (257 / 64))
        (convex_Icc _ _) W G v (2 * ε)
        (fun u hu => (hrow u hu).1)
        (fun u hu => (hrow u hu).2)
        (7 / 2) t comparison_time_mem ht
    _ ≤ 2 * ε := mul_le_of_le_one_right hK (distance_to_comparison_time t ht)

-- The competitor is arbitrary, so a single displacement estimate
-- controls all choices made after the time slice has been read.
private theorem transfer_competitor
    (w w₀ : Q) (v K : ℝ) (h : ‖v • (w - w₀)‖ ≤ K) (P : Q) :
    ‖v • (w - P)‖ ≤ ‖v • (w₀ - P)‖ + K := by
  have hsplit : w - P = (w₀ - P) + (w - w₀) := by abel
  calc
    ‖v • (w - P)‖ = ‖v • (w₀ - P) + v • (w - w₀)‖ := by
      rw [hsplit, smul_add]
    _ ≤ ‖v • (w₀ - P)‖ + ‖v • (w - w₀)‖ := norm_add_le _ _
    _ ≤ ‖v • (w₀ - P)‖ + K := add_le_add le_rfl h

private theorem temporal_comparison (v : ℝ) :
    ∀ (l m A r s : ℝ → Q) (ε : ℝ),
    let I := Set.Icc (11 / 4 : ℝ) (257 / 64)
    let t₀ : ℝ := 7 / 2
    let W := fun t => m t * star (l t)
    0 ≤ ε →
    (∀ t ∈ I, (A t).re = 0 ∧
      HasDerivAt l (r t + l t * A t) t ∧ HasDerivAt m (s t + m t * A t) t ∧
      ‖l t‖ ≤ 2 ∧ ‖m t‖ ≤ 2 ∧ ‖v • r t‖ + ‖v • s t‖ ≤ ε) →
    ∀ t ∈ I, HasDerivAt W (s t * star (l t) + m t * star (r t)) t ∧
      ‖v • (W t - W t₀)‖ ≤ 2 * ε ∧
      ∀ P : Q, ‖v • (W t - P)‖ ≤ ‖v • (W t₀ - P)‖ + 2 * ε := by
  intro l m A r s ε I t₀ W hε hraw
  let G := fun u => s u * star (l u) + m u * star (r u)
  have hrow : ∀ u ∈ I, HasDerivAt W (G u) u ∧ ‖v • G u‖ ≤ 2 * ε := by
    intro u hu
    obtain ⟨hA, hl, hm, hl', hm', he⟩ := hraw u hu
    exact temporal_row l m u (A u) (r u) (s u) v ε hA hl hm hl' hm' he
  intro t ht
  have hw : ‖v • (W t - W t₀)‖ ≤ 2 * ε :=
    window_displacement W G v ε hε hrow t ht
  exact ⟨(hrow t ht).1, hw, transfer_competitor (W t) (W t₀) v (2 * ε) hw⟩

theorem one_temporal_quaternion_product_needs_only_one_comparison_slice :
    ∀ v : ℝ,
    (∀ (B C : Fin 4 → E4 → Q) (L M : E4 → Q) (x : E4),
    let d := fun (i : Fin 4) (f : E4 → Q) (y : E4) =>
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    let D := fun (U' V' : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (y : E4) =>
      d i f y + U' i y * f y - f y * V' i y
    let T := fun z => M z * star (L z)
    DifferentiableAt ℝ L x → DifferentiableAt ℝ M x →
    ‖L x‖ ≤ 2 → ‖M x‖ ≤ 2 →
    (∀ i, (B i x).re = 0 ∧ (C i x).re = 0) →
    DifferentiableAt ℝ T x ∧
    ∀ i, D B B i T x = D B C i M x * star (L x) + M x * star (D B C i L x) ∧
      ‖v • D B B i T x‖ ≤ 2 * (‖v • D B C i M x‖ + ‖v • D B C i L x‖)) ∧
    ∀ (l m A r s : ℝ → Q) (ε : ℝ),
    let I := Set.Icc (11 / 4 : ℝ) (257 / 64)
    let t₀ : ℝ := 7 / 2
    let W := fun t => m t * star (l t)
    0 ≤ ε →
    (∀ t ∈ I, (A t).re = 0 ∧
      HasDerivAt l (r t + l t * A t) t ∧ HasDerivAt m (s t + m t * A t) t ∧
      ‖l t‖ ≤ 2 ∧ ‖m t‖ ≤ 2 ∧ ‖v • r t‖ + ‖v • s t‖ ≤ ε) →
    ∀ t ∈ I, HasDerivAt W (s t * star (l t) + m t * star (r t)) t ∧
      ‖v • (W t - W t₀)‖ ≤ 2 * ε ∧
      ∀ P : Q, ‖v • (W t - P)‖ ≤ ‖v • (W t₀ - P)‖ + 2 * ε := by
  intro v
  exact ⟨spatial_comparison v, temporal_comparison v⟩

private theorem checkedExpected :
  ∀ v : ℝ,
    (∀ (B C : Fin 4 → E4 → Q) (L M : E4 → Q) (x : E4),
    let d := fun (i : Fin 4) (f : E4 → Q) (y : E4) =>
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    let D := fun (U' V' : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (y : E4) =>
      d i f y + U' i y * f y - f y * V' i y
    let T := fun z => M z * star (L z)
    DifferentiableAt ℝ L x → DifferentiableAt ℝ M x →
    ‖L x‖ ≤ 2 → ‖M x‖ ≤ 2 →
    (∀ i, (B i x).re = 0 ∧ (C i x).re = 0) →
    DifferentiableAt ℝ T x ∧
    ∀ i, D B B i T x = D B C i M x * star (L x) + M x * star (D B C i L x) ∧
      ‖v • D B B i T x‖ ≤ 2 * (‖v • D B C i M x‖ + ‖v • D B C i L x‖)) ∧
    ∀ (l m A r s : ℝ → Q) (ε : ℝ),
    let I := Set.Icc (11 / 4 : ℝ) (257 / 64)
    let t₀ : ℝ := 7 / 2
    let W := fun t => m t * star (l t)
    0 ≤ ε →
    (∀ t ∈ I, (A t).re = 0 ∧
      HasDerivAt l (r t + l t * A t) t ∧ HasDerivAt m (s t + m t * A t) t ∧
      ‖l t‖ ≤ 2 ∧ ‖m t‖ ≤ 2 ∧ ‖v • r t‖ + ‖v • s t‖ ≤ ε) →
    ∀ t ∈ I, HasDerivAt W (s t * star (l t) + m t * star (r t)) t ∧
      ‖v • (W t - W t₀)‖ ≤ 2 * ε ∧
      ∀ P : Q, ‖v • (W t - P)‖ ≤ ‖v • (W t₀ - P)‖ + 2 * ε := one_temporal_quaternion_product_needs_only_one_comparison_slice

end KnotHolonomy.ProofExecution20261113.OriginalOneTemporalQuaternionProductNeedsOnlyOneComparisonSlice
