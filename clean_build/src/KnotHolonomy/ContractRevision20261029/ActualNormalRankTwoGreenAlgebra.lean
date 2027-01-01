import KnotHolonomy.ContractRevision20261029.ActualCovariantDivergence
import KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion

/-! Finite-coordinate algebra for the original rank-two Green identity.
Both covariant slots, the full reference connection, and the ordered
tensor contraction are retained. These lemmas introduce no field equation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreenAlgebra

variable {n : ℕ}

theorem sum_three_reverse (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f k j i := by
  calc
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, f i j k := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, f i j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Differentiation of the second inverse metric gives precisely the two
slot corrections, while the remaining covariant slot stays explicit. -/
theorem actualRankTwo_connection_contraction
    (H : Matrix (Fin n) (Fin n) ℝ) (G : Fin n → Fin n → ℝ)
    (P : Fin n → Fin n → Fin n → ℝ) (c : Fin n) :
    (∑ b : Fin n, ∑ d : Fin n,
      ((-(∑ e : Fin n, G b e * H e d) - ∑ e : Fin n, H b e * G d e) * P b c d)) -
      (∑ e : Fin n, G e c * ∑ b : Fin n, ∑ d : Fin n, H b d * P b e d) =
    -(∑ b : Fin n, ∑ d : Fin n, H b d *
      ((∑ e : Fin n, G e b * P e c d) +
        (∑ e : Fin n, G e c * P b e d) + ∑ e : Fin n, G e d * P b c e)) := by
  have hb : (∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
      G b e * H e d * P b c d) =
      ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n, H b d * (G e b * P e c d) := by
    rw [sum_three_reverse]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hd : (∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
      H b e * G d e * P b c d) =
      ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n, H b d * (G e d * P b c e) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hc : (∑ e : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      G e c * (H b d * P b e d)) =
      ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n, H b d * (G e c * P b e d) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp only [sub_mul,neg_mul,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,mul_add,Finset.sum_add_distrib]
  rw [hb,hd,hc]
  ring

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem actualRankTwo_fiber_connection_cancellation
    (B : W →L[ℝ] W) (hB : ∀ u v, inner ℝ (B u) v + inner ℝ u (B v) = 0)
    (G : Fin n → Fin n → ℝ) (u du : Fin n → W)
    (v dv : Fin n → Fin n → W) (b c d : Fin n) :
    inner ℝ (du b + B (u b) - ∑ e : Fin n, G e b • u e) (v c d) +
      inner ℝ (u b) (dv c d + B (v c d) -
        (∑ e : Fin n, G e c • v e d) - ∑ e : Fin n, G e d • v c e) =
    inner ℝ (du b) (v c d) + inner ℝ (u b) (dv c d) -
      ((∑ e : Fin n, G e b * inner ℝ (u e) (v c d)) +
        (∑ e : Fin n, G e c * inner ℝ (u b) (v e d)) +
        ∑ e : Fin n, G e d * inner ℝ (u b) (v c e)) := by
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  linarith [hB (u b) (v c d)]

/-- Covariant derivative of the metric-contracted one-form obtained by
pairing the SAME one-form with a rank-two tensor. -/
theorem actualRankTwo_contracted_derivative
    (H : Matrix (Fin n) (Fin n) ℝ) (G : Fin n → Fin n → ℝ)
    (B : W →L[ℝ] W) (hB : ∀ u v, inner ℝ (B u) v + inner ℝ u (B v) = 0)
    (u du : Fin n → W) (v dv : Fin n → Fin n → W) (c : Fin n) :
    (∑ b : Fin n, ∑ d : Fin n,
      (((-(∑ e : Fin n, G b e * H e d) - ∑ e : Fin n, H b e * G d e) *
        inner ℝ (u b) (v c d)) +
      H b d * (inner ℝ (du b) (v c d) + inner ℝ (u b) (dv c d)))) -
      (∑ e : Fin n, G e c * ∑ b : Fin n, ∑ d : Fin n, H b d * inner ℝ (u b) (v e d)) =
    ∑ b : Fin n, ∑ d : Fin n, H b d *
      (inner ℝ (du b + B (u b) - ∑ e : Fin n, G e b • u e) (v c d) +
        inner ℝ (u b) (dv c d + B (v c d) -
          (∑ e : Fin n, G e c • v e d) - ∑ e : Fin n, G e d • v c e)) := by
  simp_rw [actualRankTwo_fiber_connection_cancellation B hB G u du v dv]
  have h := actualRankTwo_connection_contraction H G
    (fun b c d => inner ℝ (u b) (v c d)) c
  simp only [Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib]
  linarith only [h]

#print axioms actualRankTwo_connection_contraction
#print axioms actualRankTwo_fiber_connection_cancellation
#print axioms actualRankTwo_contracted_derivative
end KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreenAlgebra
end
