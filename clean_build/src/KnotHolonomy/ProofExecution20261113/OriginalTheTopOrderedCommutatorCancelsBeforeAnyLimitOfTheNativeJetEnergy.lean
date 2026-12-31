import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open private orderedSplits orderedSplits_length from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
open private originalModelCommutator_inner_adj from
  KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
set_option maxHeartbeats 430000000
set_option maxRecDepth 112000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTopOrderedCommutatorCancelsBeforeAnyLimitOfTheNativeJetEnergy

universe u v

private theorem model_self_zero (x : ASDAdjoint.AdjointModel) :
    originalModelCommutatorBilinear x x = 0 := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd SU2Model
    (originalModelCommutatorBilinear x x) = 0
  rw [originalModelCommutatorBilinear_full_value, sub_self]

private theorem model_top_vanishes (x y : ASDAdjoint.AdjointModel) :
    ⟪x, originalModelCommutatorBilinear x y⟫_ℝ = 0 := by
  rw [← originalModelCommutator_inner_adj x x y, model_self_zero, inner_zero_left]

section Fiber

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem fiber_top_vanishes
    (U : H ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (br : H → H → H)
    (hbr : ∀ x y, U (br x y) = originalModelCommutatorBilinear (U x) (U y))
    (x y : H) : ⟪x, br x y⟫_ℝ = 0 := by
  calc
    ⟪x, br x y⟫_ℝ = ⟪U x, U (br x y)⟫_ℝ := (U.inner_map_map x (br x y)).symm
    _ = 0 := by rw [hbr, model_top_vanishes]

private theorem fiber_bracket_bound
    (U : H ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (br : H → H → H)
    (hbr : ∀ x y, U (br x y) = originalModelCommutatorBilinear (U x) (U y))
    {a b : ℝ} (ha : 0 ≤ a) (x y : H) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖br x y‖ ≤ ‖originalModelCommutatorBilinear‖ * a * b := by
  let L := originalModelCommutatorBilinear
  have hleft : ‖L (U x)‖ ≤ ‖L‖ * a := by
    refine (L.le_opNorm (U x)).trans ?_
    rw [U.norm_map]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  calc
    ‖br x y‖ = ‖L (U x) (U y)‖ := by
      exact (U.norm_map (br x y)).symm.trans (congrArg norm (hbr x y))
    _ ≤ ‖L (U x)‖ * ‖U y‖ := (L (U x)).le_opNorm (U y)
    _ ≤ ‖L‖ * a * b := by
      rw [U.norm_map]
      exact mul_le_mul hleft hy (norm_nonneg _) (mul_nonneg originalModelCommutatorBilinear.opNorm_nonneg ha)

end Fiber

section Splits

variable {V : Type v}

private def putDirection (v : V) (t : List V × List V) :
    List (List V × List V) :=
  [(v :: t.1, t.2), (t.1, v :: t.2)]

private theorem split_cons (v : V) (ds : List V) :
    orderedSplits (v :: ds) = (orderedSplits ds).flatMap (putDirection v) := by
  rfl

private theorem length_putDirection (v : V) (ts : List (List V × List V)) :
    (ts.flatMap (putDirection v)).length = ts.length * 2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have htwo : (putDirection v t).length = 2 := rfl
    rw [htwo]
    omega

private theorem count_ordered_splits (ds : List V) :
    (orderedSplits ds).length = 2 ^ ds.length := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    rw [split_cons, length_putDirection, ih, List.length_cons, pow_succ]

-- Splits are counted with multiplicity, including when directions repeat.
private theorem ordered_splits_first (ds : List V) :
    ∃ ts : List (List V × List V),
      orderedSplits ds = (ds, []) :: ts ∧
      ∀ t ∈ ts, t.1.length < ds.length := by
  induction ds with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons v ds ih =>
    obtain ⟨ts, heq, hsmall⟩ := ih
    refine ⟨(ds, [v]) :: ts.flatMap (putDirection v), ?_, ?_⟩
    · rw [split_cons, heq, List.flatMap_cons]
      rfl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Nat.lt_succ_self _
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      have hs' := hsmall s hs
      simp only [putDirection, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact Nat.succ_lt_succ hs'
      · exact Nat.lt_succ_of_lt hs'

private theorem lower_splits (j : ℕ) (ds : List V) (hd : ds.length = j) :
    ∃ ts : List (List V × List V),
      orderedSplits ds = (ds, []) :: ts ∧ ts.length ≤ 2 ^ j ∧
      ∀ t ∈ ts, t.1.length < j ∧ t.2.length ≤ j := by
  obtain ⟨ts, heq, hsmall⟩ := ordered_splits_first ds
  refine ⟨ts, heq, ?_, ?_⟩
  · have hcount := count_ordered_splits ds
    rw [heq, List.length_cons, hd] at hcount
    exact Nat.le_of_succ_le (le_of_eq hcount)
  · rintro ⟨p,q⟩ ht
    have hmem : (p,q) ∈ orderedSplits ds := by
      rw [heq]
      exact List.mem_cons_of_mem _ ht
    have hlen := orderedSplits_length hmem
    refine ⟨hd ▸ hsmall (p,q) ht, ?_⟩
    change q.length ≤ j
    omega

end Splits

section Bounds

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type v}

omit [InnerProductSpace ℝ H] in
private theorem norm_list_sum_le_length {T : Type v} (f : T → H)
    (ts : List T) (r : ℝ) (h : ∀ t ∈ ts, ‖f t‖ ≤ r) :
    ‖(ts.map f).sum‖ ≤ (ts.length : ℝ) * r := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hhead : ‖f t‖ ≤ r := h t (List.mem_cons_self ..)
    have htail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc
      ‖f t + (ts.map f).sum‖ ≤ ‖f t‖ + ‖(ts.map f).sum‖ := norm_add_le _ _
      _ ≤ r + (ts.length : ℝ) * r := add_le_add hhead htail
      _ = ((ts.length : ℝ) + 1) * r := by ring

private theorem lower_vector_bound
    (U : H ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (br : H → H → H)
    (hbr : ∀ x y, U (br x y) = originalModelCommutatorBilinear (U x) (U y))
    (A B : List V → H) (j : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ l : List V, l.length < j → ‖A l‖ ≤ a)
    (hB : ∀ l : List V, l.length ≤ j → ‖B l‖ ≤ b)
    (ts : List (List V × List V)) (hc : ts.length ≤ 2 ^ j)
    (hs : ∀ t ∈ ts, t.1.length < j ∧ t.2.length ≤ j) :
    ‖(ts.map (fun t => br (A t.1) (B t.2))).sum‖ ≤
      ((2 ^ j : ℕ) : ℝ) * (‖originalModelCommutatorBilinear‖ * a * b) := by
  have hc' : (ts.length : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hc
  have hr : 0 ≤ ‖originalModelCommutatorBilinear‖ * a * b :=
    mul_nonneg (mul_nonneg originalModelCommutatorBilinear.opNorm_nonneg ha) hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' hr)
  apply norm_list_sum_le_length
  intro t ht
  exact fiber_bracket_bound U br hbr ha (A t.1) (B t.2)
    (hA t.1 (hs t ht).1) (hB t.2 (hs t ht).2)

private theorem paired_split_bound
    (U : H ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (br : H → H → H)
    (hbr : ∀ x y, U (br x y) = originalModelCommutatorBilinear (U x) (U y))
    (A B : List V → H) (j : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ l : List V, l.length < j → ‖A l‖ ≤ a)
    (hB : ∀ l : List V, l.length ≤ j → ‖B l‖ ≤ b)
    (ds : List V) (hd : ds.length = j) :
    |⟪A ds, ((orderedSplits ds).map (fun t => br (A t.1) (B t.2))).sum⟫_ℝ| ≤
      ‖A ds‖ * (((2 ^ j : ℕ) : ℝ) * (‖originalModelCommutatorBilinear‖ * a * b)) := by
  obtain ⟨ts, heq, hc, hs⟩ := lower_splits j ds hd
  have htail := lower_vector_bound U br hbr A B j a b ha hb hA hB ts hc hs
  rw [heq, List.map_cons, List.sum_cons, inner_add_right]
  have hzero := fiber_top_vanishes U br hbr (A ds) (B [])
  simp only [hzero, zero_add]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left htail (norm_nonneg _))

end Bounds

section Rows

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type} [Fintype I] {d : ℕ}

private theorem inner_by_rows (F : H →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x z : I → H) (X Z : EuclideanSpace ℝ (I × Fin d))
    (hX : ∀ i k, X (i,k) = F (x i) k)
    (hZ : ∀ i k, Z (i,k) = F (z i) k) :
    ⟪X, Z⟫_ℝ = ∑ i, ⟪x i, z i⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← F.inner_map_map (x i) (z i), PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [hX i k, hZ i k]

private theorem row_norm_le (F : H →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : I → H) (X : EuclideanSpace ℝ (I × Fin d))
    (hX : ∀ i k, X (i,k) = F (x i) k) (i : I) :
    ‖x i‖ ≤ ‖X‖ := by
  have hsum := inner_by_rows F x x X X hX hX
  simp only [real_inner_self_eq_norm_sq] at hsum
  have hs : ‖x i‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hs (norm_nonneg _)

private theorem bound_all_rows (F : H →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x z : I → H) (X Z : EuclideanSpace ℝ (I × Fin d))
    (hX : ∀ i k, X (i,k) = F (x i) k)
    (hZ : ∀ i k, Z (i,k) = F (z i) k)
    (R : ℝ) (hr : 0 ≤ R)
    (h : ∀ i, |⟪x i,z i⟫_ℝ| ≤ ‖x i‖ * R) :
    |⟪X,Z⟫_ℝ| ≤ (Fintype.card I : ℝ) * (‖X‖ * R) := by
  rw [inner_by_rows F x z X Z hX hZ]
  calc
    |∑ i, ⟪x i,z i⟫_ℝ| ≤ ∑ i, |⟪x i,z i⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, ‖X‖ * R := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact (h i).trans (mul_le_mul_of_nonneg_right (row_norm_le F x X hX i) hr)
    _ = (Fintype.card I : ℝ) * (‖X‖ * R) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Rows


theorem the_literal_ordered_splits_pair_against_the_same_top_row_using_only_strictly_lower_left_factors :
  ∀ (j d : ℕ) (I : Type) [Fintype I], ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (F : H →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (U : H ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
      (br : H → H → H),
      (∀ x y, U (br x y) = originalModelCommutatorBilinear (U x) (U y)) →
      ∀ {V : Type v} (dir : I → List V) (A B : I → List V → H)
        (X Z : EuclideanSpace ℝ (I × Fin d)) (a b : ℝ), 0 ≤ a → 0 ≤ b →
        (∀ i, (dir i).length = j) →
        (∀ i (l : List V), l.length < j → ‖A i l‖ ≤ a) →
        (∀ i (l : List V), l.length ≤ j → ‖B i l‖ ≤ b) →
        (∀ i k, X (i,k) = F (A i (dir i)) k) →
        (∀ i k, Z (i,k) = F (((orderedSplits (dir i)).map
          (fun t => br (A i t.1) (B i t.2))).sum) k) →
        |⟪X,Z⟫_ℝ| ≤ C * ‖X‖ * a * b := by
  intro j d I instI
  let N : ℝ := ((2 ^ j : ℕ) : ℝ)
  let K := ‖originalModelCommutatorBilinear‖
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hk : 0 ≤ K := originalModelCommutatorBilinear.opNorm_nonneg
  refine ⟨(Fintype.card I : ℝ) * N * K,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) hk, ?_⟩
  intro H instH instInner F U br hbr V dir A B X Z a b ha hb hd hA hB hX hZ
  let x : I → H := fun i => A i (dir i)
  let z : I → H := fun i => ((orderedSplits (dir i)).map
    (fun t => br (A i t.1) (B i t.2))).sum
  let R := N * (K * a * b)
  have hr : 0 ≤ R := mul_nonneg hn (mul_nonneg (mul_nonneg hk ha) hb)
  have hrow : ∀ i, |⟪x i,z i⟫_ℝ| ≤ ‖x i‖ * R := by
    intro i
    exact paired_split_bound U br hbr (A i) (B i) j a b ha hb
      (hA i) (hB i) (dir i) (hd i)
  refine (bound_all_rows F x z X Z hX hZ R hr hrow).trans ?_
  dsimp only [R]
  exact le_of_eq (by ring)

end KnotHolonomy.ProofExecution20261113.OriginalTheTopOrderedCommutatorCancelsBeforeAnyLimitOfTheNativeJetEnergy
