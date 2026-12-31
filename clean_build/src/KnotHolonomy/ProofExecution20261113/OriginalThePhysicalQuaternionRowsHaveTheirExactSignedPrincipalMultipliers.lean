import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (firstPairs)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
  (G4 I C signedRaw signedPrincipal pair3 same_signed_principal_has_its_literal_trace_and_self_dual_rows)
open scoped BigOperators Matrix Matrix.Norms.Elementwise Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuaternionRowsHaveTheirExactSignedPrincipalMultipliers

-- In the test formula the ordered indices are i,j.  In the matrix
-- of the first-order operator they are j,i, with j the derivative.
private def entry (p : Fin 6) (i j : Fin 4) : ℝ :=
  if i = pairFirst p ∧ j = pairSecond p then 1 else 0

private def alternating (p : Fin 6) (j i : Fin 4) : ℝ :=
  entry p j i - entry p i j

private def physicalTest (G : G4) (ε : ℝ) (k : Fin 3) (i j : Fin 4) : ℝ :=
  -(ε * entry (firstPairs k) i j +
    ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q * entry q i j)

private def weight (G : G4) (ε : ℝ) (k : Fin 3) (q : Fin 6) : ℝ :=
  (if q = firstPairs k then 1 else 0) +
    ε * physicalHodgeCoefficient G (firstPairs k) q

private theorem selected_pair (k : Fin 3) : pair3 k = firstPairs k := by
  rfl

private theorem transpose_entry (q : Fin 6) (j i : Fin 4) :
    (if j = pairSecond q ∧ i = pairFirst q then (1 : ℝ) else 0) =
      entry q i j := by
  unfold entry
  simp only [and_comm]

-- Keep both orientations.  Only the square of the sign can be removed.
private theorem orientation_square (ε : ℝ) (hε : |ε| = 1) :
    ε * ε = 1 := by
  calc
    ε * ε = |ε| ^ 2 := by rw [sq_abs, sq]
    _ = 1 := by rw [hε, one_pow]

private theorem rates_nonzero (ρ ε : ℝ) (hρ : 0 < ρ) (hε : |ε| = 1) :
    ∀ a : Fin 4, (if a = 0 then -ρ else ε) ≠ 0 := by
  have hn : ε ≠ 0 := by
    intro he
    rw [he, abs_zero] at hε
    exact zero_ne_one hε
  intro a
  split
  · exact neg_ne_zero.mpr hρ.ne'
  · exact hn

-- The same six weights occur in a single matrix entry and in the
-- contraction against all four derivatives.
private theorem weighted_sum (G : G4) (ε : ℝ) (k : Fin 3) (v : Fin 6 → ℝ) :
    (∑ q : Fin 6, weight G ε k q * v q) =
      v (firstPairs k) +
        ε * ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q * v q := by
  simp [weight, add_mul, Finset.sum_add_distrib, ite_mul, Finset.mul_sum, mul_assoc]

private theorem raw_as_weights (G : G4) (ε : ℝ) (k : Fin 3) (j i : Fin 4) :
    signedRaw G ε k.succ j i =
      ∑ q : Fin 6, weight G ε k q * alternating q j i := by
  simp only [signedRaw, Fin.cases_succ, selected_pair]
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun t : ℝ => weight G ε k q * (entry q j i - t))
    (transpose_entry q j i)

private theorem raw_expansion (G : G4) (ε : ℝ) (k : Fin 3) (j i : Fin 4) :
    signedRaw G ε k.succ j i =
      alternating (firstPairs k) j i +
        ε * ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q *
          alternating q j i := by
  rw [raw_as_weights]
  exact weighted_sum G ε k (fun q => alternating q j i)

private theorem test_expansion (G : G4) (ε : ℝ) (k : Fin 3) (j i : Fin 4) :
    physicalTest G ε k i j - physicalTest G ε k j i =
      ε * alternating (firstPairs k) j i +
        ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q *
          alternating q j i := by
  simp only [physicalTest, alternating, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem test_is_scaled_raw (G : G4) (ε : ℝ) (hε : |ε| = 1)
    (k : Fin 3) (j i : Fin 4) :
    physicalTest G ε k i j - physicalTest G ε k j i =
      ε * signedRaw G ε k.succ j i := by
  rw [test_expansion, raw_expansion, mul_add, ← mul_assoc, orientation_square ε hε,
    one_mul]

private theorem physical_entries (G : G4) (ρ ε : ℝ) (hε : |ε| = 1)
    (a j i : Fin 4) :
    Fin.cases (-(ρ * G⁻¹ j i))
        (fun k => physicalTest G ε k i j - physicalTest G ε k j i) a =
      (if a = 0 then -ρ else ε) * signedRaw G ε a j i := by
  cases a using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero, ↓reduceIte, signedRaw, neg_mul]
  | succ k =>
    simp only [Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
    exact test_is_scaled_raw G ε hε k j i

-- Coordinate extraction precedes the sum over the six pairs.  This
-- leaves the colour b untouched throughout the contraction.
private theorem select_entry (q : Fin 6) (z : Fin 4 → C) (b : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4, entry q j i * (z j).ofLp (b,i)) =
      (z (pairFirst q)).ofLp (b,pairSecond q) := by
  rw [Finset.sum_eq_single (pairFirst q)]
  · simp [entry, ite_mul]
  · intro j _ hj
    simp [entry, hj]
  · simp

private theorem select_transpose (q : Fin 6) (z : Fin 4 → C) (b : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4, entry q i j * (z j).ofLp (b,i)) =
      (z (pairSecond q)).ofLp (b,pairFirst q) := by
  rw [Finset.sum_eq_single (pairSecond q)]
  · simp [entry, ite_mul]
  · intro j _ hj
    simp [entry, hj]
  · simp

private def exterior (z : Fin 4 → C) (b : Fin 3) (q : Fin 6) : ℝ :=
  (z (pairFirst q)).ofLp (b,pairSecond q) -
    (z (pairSecond q)).ofLp (b,pairFirst q)

private theorem contract_pair (q : Fin 6) (z : Fin 4 → C) (b : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4, alternating q j i * (z j).ofLp (b,i)) =
      exterior z b q := by
  simp only [alternating, sub_mul, Finset.sum_sub_distrib,
    select_entry, select_transpose, exterior]

private theorem contract_weights (w : Fin 6 → ℝ) (z : Fin 4 → C) (b : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4,
      (∑ q : Fin 6, w q * alternating q j i) * (z j).ofLp (b,i)) =
      ∑ q : Fin 6, w q * exterior z b q := by
  calc
    _ = ∑ j : Fin 4, ∑ q : Fin 6, ∑ i : Fin 4,
        w q * (alternating q j i * (z j).ofLp (b,i)) := by
      simp only [Finset.sum_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ q : Fin 6, ∑ j : Fin 4, ∑ i : Fin 4,
        w q * (alternating q j i * (z j).ofLp (b,i)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      simp only [← Finset.mul_sum]
      rw [contract_pair]

private theorem contract_raw_succ (G : G4) (ε : ℝ) (z : Fin 4 → C)
    (b k : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4, signedRaw G ε k.succ j i * (z j).ofLp (b,i)) =
      exterior z b (firstPairs k) +
        ε * ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q *
          exterior z b q := by
  simp only [raw_as_weights]
  rw [contract_weights (weight G ε k) z b]
  exact weighted_sum G ε k (exterior z b)

private theorem contract_raw (G : G4) (ε : ℝ) (z : Fin 4 → C)
    (b : Fin 3) (a : Fin 4) :
    (∑ j : Fin 4, ∑ i : Fin 4, signedRaw G ε a j i * (z j).ofLp (b,i)) =
      (∑ j : Fin 4, signedPrincipal G ε j (z j)).ofLp (b,a) := by
  have rows :=
    same_signed_principal_has_its_literal_trace_and_self_dual_rows G ε z b
  cases a using Fin.cases with
  | zero =>
    rw [rows.1]
    simp only [signedRaw, Fin.cases_zero]
  | succ k =>
    rw [contract_raw_succ]
    exact (rows.2 k).symm

private theorem contract_scaled (G : G4) (ε : ℝ)
    (P : Fin 4 → Fin 4 → Fin 4 → ℝ) (rate : Fin 4 → ℝ)
    (hP : ∀ a j i, P a j i = rate a * signedRaw G ε a j i)
    (z : Fin 4 → C) (b : Fin 3) (a : Fin 4) :
    (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) =
      rate a * (∑ j : Fin 4, signedPrincipal G ε j (z j)).ofLp (b,a) := by
  rw [← contract_raw G ε z b a]
  simp only [hP, Finset.mul_sum, mul_assoc]

-- The right side contains the same scalar for each colour.  Inverting
-- the rate therefore yields a single vector in the twelve coordinates.
private theorem divide_row (rate : Fin 4 → ℝ) (hn : ∀ a, rate a ≠ 0)
    (v : C) (f : Fin 4 → ℝ) (b : Fin 3) (a : Fin 4) :
    rate a * v.ofLp (b,a) = f a ↔ v.ofLp (b,a) = (rate a)⁻¹ * f a := by
  constructor
  · intro he
    rw [← he, ← mul_assoc, inv_mul_cancel₀ (hn a), one_mul]
  · intro he
    rw [he, ← mul_assoc, mul_inv_cancel₀ (hn a), one_mul]

private theorem divide_coordinates (rate : Fin 4 → ℝ) (hn : ∀ a, rate a ≠ 0)
    (v : C) (f : Fin 4 → ℝ) :
    (∀ (b : Fin 3) (a : Fin 4), rate a * v.ofLp (b,a) = f a) ↔
      v = (WithLp.toLp 2 (fun p : I => (rate p.2)⁻¹ * f p.2) : C) := by
  constructor
  · intro h
    apply PiLp.ext
    rintro ⟨b,a⟩
    exact (divide_row rate hn v f b a).mp (h b a)
  · intro h b a
    apply (divide_row rate hn v f b a).mpr
    exact congrArg (fun u : C => u.ofLp (b,a)) h

private theorem divide_contraction (G : G4) (ε : ℝ)
    (P : Fin 4 → Fin 4 → Fin 4 → ℝ) (rate : Fin 4 → ℝ)
    (hn : ∀ a, rate a ≠ 0) (z : Fin 4 → C)
    (hr : ∀ (b : Fin 3) (a : Fin 4),
      (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) =
        rate a * (∑ j : Fin 4, signedPrincipal G ε j (z j)).ofLp (b,a))
    (f : Fin 4 → ℝ) :
    (∀ (b : Fin 3) (a : Fin 4),
      (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) = f a) ↔
      (∑ j : Fin 4, signedPrincipal G ε j (z j)) =
        (WithLp.toLp 2 (fun p : I => (rate p.2)⁻¹ * f p.2) : C) := by
  rw [← divide_coordinates rate hn]
  constructor
  · intro h b a
    exact (hr b a).symm.trans (h b a)
  · intro h b a
    exact (hr b a).trans (h b a)

/-- The weak trace row carries minus the density, while all three
self-dual rows carry precisely the retained orientation sign. -/
theorem the_physical_quaternion_rows_have_their_exact_signed_principal_multipliers :
    ∀ (G : G4) (ρ ε : ℝ), 0 < ρ → |ε| = 1 →
    let e := fun (p : Fin 6) (i j : Fin 4) =>
      if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
    let c := fun (k : Fin 3) (i j : Fin 4) =>
      -(ε * e (firstPairs k) i j +
        ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q * e q i j)
    let P := fun (a j i : Fin 4) =>
      Fin.cases (-(ρ * G⁻¹ j i)) (fun k => c k i j - c k j i) a
    let rate := fun a : Fin 4 => if a = 0 then -ρ else ε
    (∀ a, rate a ≠ 0) ∧
    (∀ a j i, P a j i = rate a * signedRaw G ε a j i) ∧
    ∀ z : Fin 4 → C,
      (∀ (b : Fin 3) (a : Fin 4),
        (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) =
          rate a * (∑ j : Fin 4, signedPrincipal G ε j (z j)).ofLp (b,a)) ∧
      ∀ f : Fin 4 → ℝ,
        ((∀ (b : Fin 3) (a : Fin 4),
          (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) = f a) ↔
          (∑ j : Fin 4, signedPrincipal G ε j (z j)) =
            (WithLp.toLp 2 (fun p : I => (rate p.2)⁻¹ * f p.2) : C)) := by
  intro G ρ ε hρ hε e c P rate
  have hn : ∀ a, rate a ≠ 0 := rates_nonzero ρ ε hρ hε
  have hp : ∀ a j i, P a j i = rate a * signedRaw G ε a j i :=
    physical_entries G ρ ε hε
  refine ⟨hn, hp, ?_⟩
  intro z
  have hr := contract_scaled G ε P rate hp z
  exact ⟨hr, divide_contraction G ε P rate hn z hr⟩

private theorem checkedExpected :
  ∀ (G : G4) (ρ ε : ℝ), 0 < ρ → |ε| = 1 →
    let e := fun (p : Fin 6) (i j : Fin 4) =>
      if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
    let c := fun (k : Fin 3) (i j : Fin 4) =>
      -(ε * e (firstPairs k) i j +
        ∑ q : Fin 6, physicalHodgeCoefficient G (firstPairs k) q * e q i j)
    let P := fun (a j i : Fin 4) =>
      Fin.cases (-(ρ * G⁻¹ j i)) (fun k => c k i j - c k j i) a
    let rate := fun a : Fin 4 => if a = 0 then -ρ else ε
    (∀ a, rate a ≠ 0) ∧
    (∀ a j i, P a j i = rate a * signedRaw G ε a j i) ∧
    ∀ z : Fin 4 → C,
      (∀ (b : Fin 3) (a : Fin 4),
        (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) =
          rate a * (∑ j : Fin 4, signedPrincipal G ε j (z j)).ofLp (b,a)) ∧
      ∀ f : Fin 4 → ℝ,
        ((∀ (b : Fin 3) (a : Fin 4),
          (∑ j : Fin 4, ∑ i : Fin 4, P a j i * (z j).ofLp (b,i)) = f a) ↔
          (∑ j : Fin 4, signedPrincipal G ε j (z j)) =
            (WithLp.toLp 2 (fun p : I => (rate p.2)⁻¹ * f p.2) : C)) := the_physical_quaternion_rows_have_their_exact_signed_principal_multipliers

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuaternionRowsHaveTheirExactSignedPrincipalMultipliers
