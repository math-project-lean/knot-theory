import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section

open Filter MeasureTheory
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

local notation "V₁" => Model 4
local notation "V₂" => EuclideanSpace ℝ (Fin 6)
local notation "e₀" => EuclideanSpace.basisFun (Fin 4) ℝ
local notation "fst₆" => ASDGeometry.pairFirst
local notation "snd₆" => ASDGeometry.pairSecond
local notation "opp₆" => ASDGeometry.complementaryPair

namespace KnotHolonomy.ProofExecution20261113.OriginalFourTrueGradientRowsGiveTheSixPairSquaredResidual

open private expand_test_covector real_coordinate_inner from
  KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

/- The two contractions use the same frame columns. The second covector
   will be d k with k fixed, so no derivative falls on a column. -/
private theorem contract_column
    (F : Fin 4 → V₁) (D : Fin 4 → V₁) (hD : ∀ i l, D i l = F l i)
    (L : V₁ →L[ℝ] ℝ) (l : Fin 4) (x : ℝ) :
    (∑ i : Fin 4, D i l * (L (e₀ i) * x)) = L (F l) * x := by
  have hexp : L (F l) = ∑ i : Fin 4, F l i * L (e₀ i) :=
    expand_test_covector F L l
  rw [hexp, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hD, mul_assoc]

private theorem contract_derivatives
    (F : Fin 4 → V₁) (D : Fin 4 → V₁) (hD : ∀ i l, D i l = F l i)
    (d : Fin 4 → V₁ →L[ℝ] ℝ) (B : Fin 4 → Fin 4 → ℝ) (l : Fin 4) :
    (∑ i : Fin 4, D i l * ∑ k : Fin 4, d k (e₀ i) * B k l) =
      ∑ k : Fin 4, d k (F l) * B k l := by
  calc
    _ = ∑ i : Fin 4, ∑ k : Fin 4, D i l * (d k (e₀ i) * B k l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ k : Fin 4, ∑ i : Fin 4, D i l * (d k (e₀ i) * B k l) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact contract_column F D hD (d k) l (B k l)

/- At a single output index the value part recovers y l. This is why
   merely knowing the antisymmetric part of the derivative would not
   suffice at the level of a single test. -/
private theorem contract_output
    (y t : V₁) (D H F : Fin 4 → V₁)
    (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
    (B : Fin 4 → Fin 4 → ℝ)
    (hy : ∀ i, y i = Y (F i)) (hD : ∀ i l, D i l = F l i)
    (hH : ∀ i l, H i l = Y (e₀ i) * t l - ∑ k, d k (e₀ i) * B k l)
    (l : Fin 4) :
    (∑ i : Fin 4, D i l * H i l) =
      y l * t l - ∑ k : Fin 4, d k (F l) * B k l := by
  calc
    _ = ∑ i : Fin 4, (D i l * (Y (e₀ i) * t l) -
          D i l * ∑ k : Fin 4, d k (e₀ i) * B k l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hH, mul_sub]
    _ = _ := by
      rw [Finset.sum_sub_distrib, contract_column F D hD Y,
        contract_derivatives F D hD d B, hy]

private theorem contract_all_outputs
    (y t : V₁) (D H F : Fin 4 → V₁)
    (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
    (B : Fin 4 → Fin 4 → ℝ)
    (hy : ∀ i, y i = Y (F i)) (hD : ∀ i l, D i l = F l i)
    (hH : ∀ i l, H i l = Y (e₀ i) * t l - ∑ k, d k (e₀ i) * B k l) :
    (∑ i : Fin 4, ⟪D i, H i⟫_ℝ) =
      ⟪y, t⟫_ℝ - ∑ k : Fin 4, ∑ l : Fin 4, d k (F l) * B k l := by
  calc
    _ = ∑ i : Fin 4, ∑ l : Fin 4, D i l * H i l := by
      apply Finset.sum_congr rfl
      intro i _
      exact real_coordinate_inner (D i) (H i)
    _ = ∑ l : Fin 4, ∑ i : Fin 4, D i l * H i l := Finset.sum_comm
    _ = ∑ l : Fin 4, (y l * t l - ∑ k : Fin 4, d k (F l) * B k l) := by
      apply Finset.sum_congr rfl
      intro l _
      exact contract_output y t D H F Y d B hy hD hH l
    _ = _ := by
      rw [Finset.sum_sub_distrib, real_coordinate_inner y t]
      exact congrArg (fun x : ℝ => (∑ l : Fin 4, y l * t l) - x) Finset.sum_comm

/- Only here do we use dimension four. Record the unordered decomposition
   before imposing antisymmetry, with the fifth pair in the order 31. -/
private theorem sum_four (f : Fin 4 → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]

private theorem six_slots (f : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 6, f (fst₆ i) (snd₆ i)) =
      f 0 1 + (f 0 2 + (f 0 3 + (f 2 3 + (f 3 1 + f 1 2)))) := by
  have h : ∀ g : Fin 6 → ℝ, (∑ i, g i) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + g 5)))) := by
    intro g
    simp [Fin.sum_univ_succ]
  exact h (fun i => f (fst₆ i) (snd₆ i))

private theorem split_ordered_pairs (f : Fin 4 → Fin 4 → ℝ) :
    (∑ k : Fin 4, ∑ l : Fin 4, f k l) =
      (∑ k : Fin 4, f k k) +
      ∑ i : Fin 6, (f (fst₆ i) (snd₆ i) + f (snd₆ i) (fst₆ i)) := by
  rw [six_slots (fun k l => f k l + f l k)]
  simp only [sum_four]
  ring

private theorem compress_skew
    (C B : Fin 4 → Fin 4 → ℝ) (hB : ∀ k l, B k l = - B l k) :
    (∑ k : Fin 4, ∑ l : Fin 4, C k l * B k l) =
      ∑ i : Fin 6, (C (fst₆ i) (snd₆ i) - C (snd₆ i) (fst₆ i)) *
        B (fst₆ i) (snd₆ i) := by
  have hdiag : (∑ k : Fin 4, C k k * B k k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : B k k = 0 := by linarith only [hB k k]
    rw [hk, mul_zero]
  rw [split_ordered_pairs (fun k l => C k l * B k l), hdiag, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [hB (snd₆ i) (fst₆ i), mul_neg, sub_mul, sub_eq_add_neg]

private def curlSlot (d : Fin 4 → V₁ →L[ℝ] ℝ) (F : Fin 4 → V₁) (i : Fin 6) : ℝ :=
  d (fst₆ i) (F (snd₆ i)) - d (snd₆ i) (F (fst₆ i))

private theorem recover_curl
    (y t : V₁) (D H F : Fin 4 → V₁)
    (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
    (B : Fin 4 → Fin 4 → ℝ) (G : V₂)
    (hy : ∀ i, y i = Y (F i)) (hD : ∀ i l, D i l = F l i)
    (hB : ∀ k l, B k l = - B l k)
    (hH : ∀ i l, H i l = Y (e₀ i) * t l - ∑ k, d k (e₀ i) * B k l)
    (hG : ∀ i, G i = B (fst₆ i) (snd₆ i)) :
    (∑ i : Fin 6, curlSlot d F i * G i) =
      ⟪y, t⟫_ℝ - ∑ i : Fin 4, ⟪D i, H i⟫_ℝ := by
  rw [contract_all_outputs y t D H F Y d B hy hD hH, sub_sub_cancel,
    compress_skew (fun k l => d k (F l)) B hB]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : ℝ => curlSlot d F i * x) (hG i)

private theorem six_inner (x y : V₂) :
    ⟪x, y⟫_ℝ = ∑ i : Fin 6, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/- Multiplication by the same scalar on both sides lets us pass from
   the unprojected probe to the two pairings against G even where χ = 0. -/
private theorem slot_product
    (A β γ G : V₂) (χ : ℝ) (C : Fin 6 → ℝ)
    (hscale : G = χ • β) (hA : ∀ i, A i = χ * (C i + γ i)) (i : Fin 6) :
    A i * β i = C i * G i + γ i * G i := by
  have hi : G i = χ * β i := congrArg (fun x : V₂ => x i) hscale
  rw [hA i, hi]
  ring

private theorem unprojected_pairing
    (A β γ G : V₂) (χ : ℝ) (C : Fin 6 → ℝ)
    (hscale : G = χ • β) (hA : ∀ i, A i = χ * (C i + γ i)) :
    ⟪A, β⟫_ℝ = (∑ i : Fin 6, C i * G i) + ⟪γ, G⟫_ℝ := by
  calc
    _ = ∑ i : Fin 6, A i * β i := six_inner A β
    _ = ∑ i : Fin 6, (C i * G i + γ i * G i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact slot_product A β γ G χ C hscale hA i
    _ = _ := by rw [Finset.sum_add_distrib, six_inner γ G]

/- The complement is a permutation of precisely the six slots just
   used. It contributes no sign of its own in the 31 convention. -/
private theorem complement_twice (i : Fin 6) : opp₆ (opp₆ i) = i := by
  fin_cases i <;> rfl

private def complementPermutation : Equiv.Perm (Fin 6) where
  toFun := opp₆
  invFun := opp₆
  left_inv := complement_twice
  right_inv := complement_twice

private theorem projected_complement
    (A β : V₂) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hβ : ∀ i : Fin 6, β i = 1 / 2 * (A i + ε * A (opp₆ i)))
    (i : Fin 6) :
    β (opp₆ i) = ε * β i := by
  rw [hβ (opp₆ i), complement_twice, hβ i]
  rcases hε with rfl | rfl <;> ring

private theorem complement_pairing
    (A β : V₂) (ε : ℝ) (hs : ∀ i : Fin 6, β (opp₆ i) = ε * β i) :
    (∑ i : Fin 6, ε * A (opp₆ i) * β i) = ⟪A, β⟫_ℝ := by
  calc
    _ = ∑ i : Fin 6, A (opp₆ i) * β (opp₆ i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hs i]
      ring
    _ = ∑ i : Fin 6, A i * β i :=
      Equiv.sum_comp complementPermutation (fun i => A i * β i)
    _ = _ := (six_inner A β).symm

/- Thus both halves of the projected norm give the very same pairing.
   No integrability of the unweighted residual is needed. -/
private theorem projection_norm
    (A β : V₂) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hβ : ∀ i : Fin 6, β i = 1 / 2 * (A i + ε * A (opp₆ i))) :
    ‖β‖ ^ 2 = ⟪A, β⟫_ℝ := by
  have hs := projected_complement A β ε hε hβ
  have htwo (i : Fin 6) :
      β i * β i = 1 / 2 * (A i * β i + ε * A (opp₆ i) * β i) := by
    calc
      _ = (1 / 2 * (A i + ε * A (opp₆ i))) * β i :=
        congrArg (fun x : ℝ => x * β i) (hβ i)
      _ = _ := by ring
  calc
    _ = ⟪β, β⟫_ℝ := (real_inner_self_eq_norm_sq β).symm
    _ = ∑ i : Fin 6, β i * β i := six_inner β β
    _ = ∑ i : Fin 6, 1 / 2 * (A i * β i + ε * A (opp₆ i) * β i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact htwo i
    _ = 1 / 2 * (⟪A, β⟫_ℝ + ⟪A, β⟫_ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        complement_pairing A β ε hs, ← six_inner A β]
    _ = _ := by ring

theorem four_true_gradient_rows_give_the_six_pair_squared_residual :
  ∀ (y t : V₁) (D H : Fin 4 → V₁) (A β γ G : V₂) (ε : ℝ),
    (ε = 1 ∨ ε = -1) →
    (∀ i : Fin 6, β i = 1 / 2 * (A i + ε * A (opp₆ i))) →
    ∀ (F : Fin 4 → V₁) (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
      (B : Fin 4 → Fin 4 → ℝ) (χ : ℝ),
    (∀ i, y i = Y (F i)) →
    (∀ i l, D i l = F l i) →
    (∀ k l, B k l = - B l k) →
    (∀ i l, H i l = Y (e₀ i) * t l - ∑ k, d k (e₀ i) * B k l) →
    (∀ i, G i = B (fst₆ i) (snd₆ i)) →
    G = χ • β →
    (∀ i, A i = χ * (d (fst₆ i) (F (snd₆ i)) - d (snd₆ i) (F (fst₆ i)) + γ i)) →
    ‖β‖ ^ 2 = ⟪y, t⟫_ℝ + ⟪γ, G⟫_ℝ - ∑ i, ⟪D i, H i⟫_ℝ := by
  intro y t D H A β γ G ε hε hβ F Y d B χ hy hD hB hH hG hscale hA
  have hcurl := recover_curl y t D H F Y d B G hy hD hB hH hG
  calc
    ‖β‖ ^ 2 = ⟪A, β⟫_ℝ := projection_norm A β ε hε hβ
    _ = (∑ i : Fin 6, curlSlot d F i * G i) + ⟪γ, G⟫_ℝ :=
      unprojected_pairing A β γ G χ (curlSlot d F) hscale hA
    _ = (⟪y, t⟫_ℝ - ∑ i : Fin 4, ⟪D i, H i⟫_ℝ) + ⟪γ, G⟫_ℝ := by
      rw [hcurl]
    _ = _ := by ring

private theorem checkedExpected :
  ∀ (y t : V₁) (D H : Fin 4 → V₁) (A β γ G : V₂) (ε : ℝ),
    (ε = 1 ∨ ε = -1) →
    (∀ i : Fin 6, β i = 1 / 2 * (A i + ε * A (opp₆ i))) →
    ∀ (F : Fin 4 → V₁) (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
      (B : Fin 4 → Fin 4 → ℝ) (χ : ℝ),
    (∀ i, y i = Y (F i)) →
    (∀ i l, D i l = F l i) →
    (∀ k l, B k l = - B l k) →
    (∀ i l, H i l = Y (e₀ i) * t l - ∑ k, d k (e₀ i) * B k l) →
    (∀ i, G i = B (fst₆ i) (snd₆ i)) →
    G = χ • β →
    (∀ i, A i = χ * (d (fst₆ i) (F (snd₆ i)) - d (snd₆ i) (F (fst₆ i)) + γ i)) →
    ‖β‖ ^ 2 = ⟪y, t⟫_ℝ + ⟪γ, G⟫_ℝ - ∑ i, ⟪D i, H i⟫_ℝ := four_true_gradient_rows_give_the_six_pair_squared_residual

end KnotHolonomy.ProofExecution20261113.OriginalFourTrueGradientRowsGiveTheSixPairSquaredResidual
