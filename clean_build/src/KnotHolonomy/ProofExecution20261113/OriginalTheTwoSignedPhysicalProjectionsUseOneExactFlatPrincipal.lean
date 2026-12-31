import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import Mathlib.Analysis.Quaternion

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
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedPhysicalProjectionsUseOneExactFlatPrincipal

private def axisSign (ε : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then ε else 1

private def entry (p : Fin 6) (i j : Fin 4) : ℝ :=
  if i = pairFirst p ∧ j = pairSecond p then 1 else 0

private def weight (ε : ℝ) (G : Gram) (p : Fin 6) (i j : Fin 4) : ℝ :=
  -(ε * entry p i j + ∑ q : Fin 6, physicalHodgeCoefficient G p q * entry q i j)

private theorem unit_abs (ε : ℝ) (hε : |ε| = 1) (i : Fin 4) :
    |axisSign ε i| = 1 := by
  by_cases hi : i = 0 <;> simp [axisSign, hi, hε]

private theorem unit_square (ε : ℝ) (hε : |ε| = 1) : ε * ε = 1 := by
  calc
    ε * ε = |ε| * |ε| := (abs_mul_abs_self ε).symm
    _ = 1 := by rw [hε, one_mul]

/- A pair reads a single ordered entry, even for a tensor without any
   symmetry. Its two indices need only be known on that support. -/
private theorem entry_sign (ε : ℝ) (p : Fin 6) (j i : Fin 4) :
    entry p j i * axisSign ε j * axisSign ε i =
      (axisSign ε (pairFirst p) * axisSign ε (pairSecond p)) * entry p j i := by
  by_cases h : j = pairFirst p ∧ i = pairSecond p
  · obtain ⟨rfl, rfl⟩ := h
    simp [entry]
  · simp [entry, h]

private theorem exterior_sign (ε : ℝ) (p : Fin 6) (j i : Fin 4) :
    exteriorEntry p j i * axisSign ε j * axisSign ε i =
      (axisSign ε (pairFirst p) * axisSign ε (pairSecond p)) * exteriorEntry p j i := by
  change (entry p j i - entry p i j) * axisSign ε j * axisSign ε i =
    (axisSign ε (pairFirst p) * axisSign ε (pairSecond p)) *
      (entry p j i - entry p i j)
  rw [sub_mul, sub_mul, entry_sign, mul_sub, mul_right_comm (entry p i j), entry_sign]

/- For the ordered list 01,02,03,23,31,12, every first pair contains
   the distinguished coordinate once, and its complement never does. -/
private theorem first_support (k : Fin 3) :
    pairFirst (firstPairs k) = 0 ∧ pairSecond (firstPairs k) ≠ 0 := by
  fin_cases k <;> decide

private theorem complement_support (k : Fin 3) :
    pairFirst (complementaryPair (firstPairs k)) ≠ 0 ∧
      pairSecond (complementaryPair (firstPairs k)) ≠ 0 := by
  fin_cases k <;> decide

private theorem first_sign (ε : ℝ) (k : Fin 3) (j i : Fin 4) :
    exteriorEntry (firstPairs k) j i * axisSign ε j * axisSign ε i =
      ε * exteriorEntry (firstPairs k) j i := by
  rw [exterior_sign]
  have h := first_support k
  simp only [axisSign, ite_eq_left h.1, ite_eq_right h.2, mul_one]

private theorem complement_sign (ε : ℝ) (k : Fin 3) (j i : Fin 4) :
    exteriorEntry (complementaryPair (firstPairs k)) j i *
      axisSign ε j * axisSign ε i =
      exteriorEntry (complementaryPair (firstPairs k)) j i := by
  rw [exterior_sign]
  have h := complement_support k
  simp only [axisSign, ite_eq_right h.1, ite_eq_right h.2, one_mul]

private theorem hodge_at_identity (p q : Fin 6) :
    physicalHodgeCoefficient (1 : Gram) p q =
      if q = complementaryPair p then 1 else 0 :=
  FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1 p q

private theorem weight_at_identity (ε : ℝ) (p : Fin 6) (i j : Fin 4) :
    weight ε 1 p i j = -(ε * entry p i j + entry (complementaryPair p) i j) := by
  simp [weight, hodge_at_identity, ite_mul]

/- The test operator subtracts the transposed coefficient. This turns
   the leading minus sign of the weight into the exterior sign. -/
private theorem antisymmetric_weight (ε : ℝ) (p : Fin 6) (j i : Fin 4) :
    weight ε 1 p i j - weight ε 1 p j i =
      ε * exteriorEntry p j i + exteriorEntry (complementaryPair p) j i := by
  rw [weight_at_identity, weight_at_identity]
  change -(ε * entry p i j + entry (complementaryPair p) i j) -
    -(ε * entry p j i + entry (complementaryPair p) j i) =
      ε * (entry p j i - entry p i j) +
        (entry (complementaryPair p) j i - entry (complementaryPair p) i j)
  rw [mul_sub]
  abel

private theorem flat_exterior (k : Fin 3) (j i : Fin 4) :
    flatPrincipal k.succ j i = exteriorEntry (firstPairs k) j i +
      exteriorEntry (complementaryPair (firstPairs k)) j i := by
  rw [← the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol.1 k.succ j i]
  simp [curvedPrincipal, hodge_at_identity, ite_mul]

private theorem signed_exterior (ε : ℝ) (k : Fin 3) (j i : Fin 4) :
    weight ε 1 (firstPairs k) i j - weight ε 1 (firstPairs k) j i =
      flatPrincipal k.succ j i * axisSign ε j * axisSign ε i := by
  rw [antisymmetric_weight, flat_exterior, add_mul, add_mul, first_sign, complement_sign]

private theorem flat_scalar (j i : Fin 4) :
    flatPrincipal 0 j i = -((1 : Gram) j i) := by
  rw [← the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol.1 0 j i]
  change -((1 : Gram)⁻¹ j i) = _
  rw [inv_one]

private theorem signed_scalar (ε : ℝ) (hε : |ε| = 1) (j i : Fin 4) :
    -((1 : Gram) j i) = flatPrincipal 0 j i * axisSign ε j * axisSign ε i := by
  rw [flat_scalar, Matrix.one_apply]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, mul_assoc, unit_square _ (unit_abs ε hε i), mul_one]
  · rw [ite_eq_right h, neg_zero, zero_mul, zero_mul]

private theorem center_read (ε : ℝ) (hε : |ε| = 1)
    (G : E4 → Gram) (ρ : E4 → ℝ) (x₀ : E4) (hG : G x₀ = 1) (hρ : ρ x₀ = 1)
    (a j i : Fin 4) :
    Fin.cases (-(ρ x₀ * (G x₀)⁻¹ j i))
      (fun k => weight ε (G x₀) (firstPairs k) i j -
        weight ε (G x₀) (firstPairs k) j i) a =
      flatPrincipal a j i * axisSign ε j * axisSign ε i := by
  rw [hG, hρ, inv_one, one_mul]
  refine Fin.cases ?_ (fun k => ?_) a
  · exact signed_scalar ε hε j i
  · exact signed_exterior ε k j i

/- Keep the quaternion entries opaque while moving the six real
   coefficients through the two coordinate sums. -/
private abbrev Tensor := Fin 4 → Fin 4 → Quaternion ℝ

private def contract (f : Fin 4 → Fin 4 → ℝ) (J : Tensor) : Quaternion ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, f i j • J i j

private theorem contract_entry (p : Fin 6) (J : Tensor) :
    contract (entry p) J = J (pairFirst p) (pairSecond p) := by
  have hrow (i : Fin 4) :
      (∑ j : Fin 4, entry p i j • J i j) =
        if i = pairFirst p then J i (pairSecond p) else 0 := by
    by_cases hi : i = pairFirst p <;> simp [entry, hi, ite_smul]
  unfold contract
  simp [hrow]

private theorem contract_add (f g : Fin 4 → Fin 4 → ℝ) (J : Tensor) :
    contract (fun i j => f i j + g i j) J = contract f J + contract g J := by
  simp only [contract, add_smul, Finset.sum_add_distrib]

private theorem contract_neg (f : Fin 4 → Fin 4 → ℝ) (J : Tensor) :
    contract (fun i j => -f i j) J = -contract f J := by
  simp only [contract, neg_smul, Finset.sum_neg_distrib]

private theorem contract_mul (t : ℝ) (f : Fin 4 → Fin 4 → ℝ) (J : Tensor) :
    contract (fun i j => t * f i j) J = t • contract f J := by
  simp only [contract, mul_smul, Finset.smul_sum]

private theorem contract_sum (f : Fin 6 → Fin 4 → Fin 4 → ℝ) (J : Tensor) :
    contract (fun i j => ∑ q : Fin 6, f q i j) J =
      ∑ q : Fin 6, contract (f q) J := by
  unfold contract
  simp only [Finset.sum_smul]
  calc
    _ = ∑ i : Fin 4, ∑ q : Fin 6, ∑ j : Fin 4, f q i j • J i j :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem contract_hodge (G : Gram) (p : Fin 6) (J : Tensor) :
    contract (fun i j => ∑ q : Fin 6, physicalHodgeCoefficient G p q * entry q i j) J =
      ∑ q : Fin 6, physicalHodgeCoefficient G p q • J (pairFirst q) (pairSecond q) := by
  rw [contract_sum (fun q i j => physicalHodgeCoefficient G p q * entry q i j)]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [contract_mul, contract_entry]

private theorem contract_weight (ε : ℝ) (G : Gram) (p : Fin 6) (J : Tensor) :
    contract (weight ε G p) J =
      -(ε • J (pairFirst p) (pairSecond p) +
        ∑ q : Fin 6, physicalHodgeCoefficient G p q • J (pairFirst q) (pairSecond q)) := by
  change contract (fun i j => -(ε * entry p i j +
    ∑ q : Fin 6, physicalHodgeCoefficient G p q * entry q i j)) J = _
  rw [contract_neg, contract_add, contract_mul, contract_entry, contract_hodge]

/- Multiplication by -ε carries the signed physical projection to
   the test weight, including the complementary term when ε = -1. -/
private theorem normalize_projection (ε : ℝ) (hε : |ε| = 1)
    (u v : Quaternion ℝ) :
    -(ε • u + v) = (-ε) • (u + ε • v) := by
  rw [neg_smul, smul_add, smul_smul, unit_square ε hε, one_smul]

private theorem physical_read (ε : ℝ) (hε : |ε| = 1)
    (G : Gram) (p : Fin 6) (J : Tensor) :
    contract (weight ε G p) J =
      (-ε) • (J (pairFirst p) (pairSecond p) +
        ε • (∑ q : Fin 6, physicalHodgeCoefficient G p q •
          J (pairFirst q) (pairSecond q))) := by
  rw [contract_weight]
  exact normalize_projection ε hε _ _

private theorem zero_read (ε : ℝ) (hε : |ε| = 1)
    (G : Gram) (p : Fin 6) (J : Tensor)
    (hz : J (pairFirst p) (pairSecond p) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient G p q •
        J (pairFirst q) (pairSecond q)) = 0) :
    ∑ i, ∑ j, weight ε G p i j • J i j = 0 := by
  change contract (weight ε G p) J = 0
  rw [physical_read ε hε, hz, smul_zero]

theorem the_two_signed_physical_projections_use_one_exact_flat_principal :
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (x₀ : E4),
  G x₀ = 1 → ρ x₀ = 1 →
  let σ := fun i : Fin 4 => if i = 0 then ε else 1
  let e := fun (p : Fin 6) (i j : Fin 4) =>
    if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
  let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
    -(ε * e (firstPairs k) i j +
      ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
  let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  let P := fun (a j i : Fin 4) (x : E4) =>
    Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
  (∀ i, |σ i| = 1) ∧
  (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) ∧
  ∀ (x : E4) (k : Fin 3) (J : Fin 4 → Fin 4 → Quaternion ℝ),
    J (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
        J (pairFirst q) (pairSecond q)) = 0 →
    ∑ i, ∑ j, c k i j x • J i j = 0 := by
  intro ε hε G ρ x₀ hG hρ σ e c g P
  refine ⟨unit_abs ε hε, ?_, ?_⟩
  · intro a j i
    exact center_read ε hε G ρ x₀ hG hρ a j i
  · intro x k J hz
    exact zero_read ε hε (G x) (firstPairs k) J hz

private theorem checkedExpected :
  ∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (x₀ : E4),
  G x₀ = 1 → ρ x₀ = 1 →
  let σ := fun i : Fin 4 => if i = 0 then ε else 1
  let e := fun (p : Fin 6) (i j : Fin 4) =>
    if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
  let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
    -(ε * e (firstPairs k) i j +
      ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
  let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  let P := fun (a j i : Fin 4) (x : E4) =>
    Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
  (∀ i, |σ i| = 1) ∧
  (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) ∧
  ∀ (x : E4) (k : Fin 3) (J : Fin 4 → Fin 4 → Quaternion ℝ),
    J (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
        J (pairFirst q) (pairSecond q)) = 0 →
    ∑ i, ∑ j, c k i j x • J i j = 0 := the_two_signed_physical_projections_use_one_exact_flat_principal

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedPhysicalProjectionsUseOneExactFlatPrincipal
