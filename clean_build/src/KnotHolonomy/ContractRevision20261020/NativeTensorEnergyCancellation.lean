import KnotHolonomy.ContractRevision20261020.NativeTensorMetricCancellation

/-!
Complete finite metric-derivative cancellation in every tensor rank.
The two occurrences of a tensor have the SAME index family and inverse
metric. The result consumes the actual inverse-metric derivative formula
and leaves precisely the original tensor covariant derivative pairing.
-/
noncomputable section
set_option autoImplicit false
open Function
open scoped BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

theorem nativeTripleSum_rotate {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) :
    (∑ i : I, ∑ j : J, ∑ k : K, f i j k) = ∑ k : K, ∑ i : I, ∑ j : J, f i j k := by
  calc
    _ = ∑ i : I, ∑ k : K, ∑ j : J, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem nativeTensorCoefficientPairing_sum_left {I : Type*} [Fintype I]
    (H : Matrix (Fin n) (Fin n) ℝ) (f : I → (Fin p → Fin n) → W)
    (S : (Fin p → Fin n) → W) :
    nativeTensorCoefficientPairing H (fun i => ∑ a : I, f a i) S =
      ∑ a : I, nativeTensorCoefficientPairing H (f a) S := by
  unfold nativeTensorCoefficientPairing
  simp only [sum_inner,Finset.mul_sum]
  exact nativeTripleSum_rotate
    (fun (i k : Fin p → Fin n) (a : I) =>
      (∏ j : Fin p, H (i j) (k j)) * ⟪f a i,S k⟫_ℝ)

theorem nativeTensorCoefficientPairing_sub_left
    (H : Matrix (Fin n) (Fin n) ℝ) (T S R : (Fin p → Fin n) → W) :
    nativeTensorCoefficientPairing H (fun i => T i - S i) R =
      nativeTensorCoefficientPairing H T R - nativeTensorCoefficientPairing H S R := by
  simp only [nativeTensorCoefficientPairing,inner_sub_left,mul_sub,Finset.sum_sub_distrib]

/-- One inverse-metric derivative contributes exactly minus twice the
corresponding LC slot correction to the SAME tensor's energy. -/
theorem nativeTensorMetric_slot_energy_variation
    (H C D : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i k, H i k = H k i)
    (hD : ∀ i k, D i k = -(∑ a : Fin n, C i a * H a k) -
      ∑ a : Fin n, H i a * C k a)
    (slot : Fin p) (T : (Fin p → Fin n) → W) :
    (∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
      (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) * D (i slot) (k slot) * ⟪T i,T k⟫_ℝ) =
      -2 * nativeTensorCoefficientPairing H (nativeTensorSlotConnection C slot T) T := by
  let R : ℝ := ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
    (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
      (∑ a : Fin n, C (i slot) a * H a (k slot)) * ⟪T i,T k⟫_ℝ
  let S : ℝ := ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
    (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
      (∑ a : Fin n, H (i slot) a * C (k slot) a) * ⟪T i,T k⟫_ℝ
  have hR : nativeTensorCoefficientPairing H (nativeTensorSlotConnection C slot T) T = R :=
    nativeTensorCoefficientPairing_slot_left H C slot T T
  have htranspose : S = R := by
    dsimp only [S,R]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    have hprod : (∏ j ∈ Finset.univ.erase slot, H (k j) (i j)) =
        ∏ j ∈ Finset.univ.erase slot, H (i j) (k j) := by
      apply Finset.prod_congr rfl
      intro j _
      exact hH (k j) (i j)
    rw [hprod,real_inner_comm (T i) (T k)]
    apply congrArg (fun r : ℝ =>
      (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) * r * ⟪T i,T k⟫_ℝ)
    apply Finset.sum_congr rfl
    intro a _
    rw [hH (k slot) a]
    ring
  calc
    _ = -R-S := by
      dsimp only [R,S]
      simp_rw [hD]
      simp only [mul_sub,mul_neg,sub_mul,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    _ = _ := by rw [htranspose,← hR]; ring

/-- Summation over every original covariant slot preserves exact
cancellation, including the empty family in rank zero. -/
theorem nativeTensorMetric_energy_variation
    (H C D : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i k, H i k = H k i)
    (hD : ∀ i k, D i k = -(∑ a : Fin n, C i a * H a k) -
      ∑ a : Fin n, H i a * C k a)
    (T : (Fin p → Fin n) → W) :
    (∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
      (∑ slot : Fin p, (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
        D (i slot) (k slot)) * ⟪T i,T k⟫_ℝ) =
      -2 * nativeTensorCoefficientPairing H
        (fun i => ∑ slot : Fin p, nativeTensorSlotConnection C slot T i) T := by
  calc
    _ = ∑ slot : Fin p, ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
          D (i slot) (k slot) * ⟪T i,T k⟫_ℝ := by
      simp only [Finset.sum_mul]
      exact nativeTripleSum_rotate _
    _ = ∑ slot : Fin p,
        -2 * nativeTensorCoefficientPairing H (nativeTensorSlotConnection C slot T) T := by
      apply Finset.sum_congr rfl
      intro slot _
      exact nativeTensorMetric_slot_energy_variation H C D hH hD slot T
    _ = _ := by
      rw [← Finset.mul_sum,← nativeTensorCoefficientPairing_sum_left]

/-- Complete scalar energy product rule after the exact LC cancellation.
Here U is the genuine fiber derivative of fixed-frame contractions; the
displayed subtraction is exactly the original native tensor correction. -/
theorem nativeTensorMetric_energy_cancellation
    (H C D : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i k, H i k = H k i)
    (hD : ∀ i k, D i k = -(∑ a : Fin n, C i a * H a k) -
      ∑ a : Fin n, H i a * C k a)
    (T U : (Fin p → Fin n) → W) :
    (∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
      ((∑ slot : Fin p, (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
          D (i slot) (k slot)) * ⟪T i,T k⟫_ℝ +
        (∏ j : Fin p, H (i j) (k j)) * (⟪U i,T k⟫_ℝ + ⟪T i,U k⟫_ℝ))) =
      2 * nativeTensorCoefficientPairing H
        (fun i => U i - ∑ slot : Fin p, nativeTensorSlotConnection C slot T i) T := by
  let V : ℝ := ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
    (∑ slot : Fin p, (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
      D (i slot) (k slot)) * ⟪T i,T k⟫_ℝ
  have hV : V = -2 * nativeTensorCoefficientPairing H
      (fun i => ∑ slot : Fin p, nativeTensorSlotConnection C slot T i) T :=
    nativeTensorMetric_energy_variation H C D hH hD T
  calc
    _ = V + nativeTensorCoefficientPairing H U T + nativeTensorCoefficientPairing H T U := by
      simp only [V,nativeTensorCoefficientPairing,mul_add,Finset.sum_add_distrib]
      ring
    _ = _ := by
      rw [hV,nativeTensorCoefficientPairing_symm H hH T U,
        nativeTensorCoefficientPairing_sub_left]
      ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
