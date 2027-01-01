import PairBound036
import ViewColour036
import SixComplex036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open scoped BigOperators Matrix RealInnerProductSpace
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

private theorem column_swap_two {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : NativeAlternating 4 2 Z) (u v : Plane) : q ![u, v] = -q ![v, u] := by
  have h := q.toAlternatingMap.map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  convert h using 1
  apply congrArg q
  funext j
  fin_cases j <;> rfl

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem column_six_inner (a b : Fin 4 → Fin 4 → W)
    (ha : ∀ i j, a i j = -a j i) (hb : ∀ i j, b i j = -b j i)
    (hda : ∀ i, a i i = 0) (hdb : ∀ i, b i i = 0) :
    (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin 4, inner ℝ (a (p 0) (p 1)) (b (p 0) (p 1))) =
      ∑ k, inner ℝ (a (pairFirst k) (pairSecond k)) (b (pairFirst k) (pairSecond k)) := by
  have ha' := Knot036.Cutoff.six_square a ha hda
  have hb' := Knot036.Cutoff.six_square b hb hdb
  have hab := Knot036.Cutoff.six_square (fun i j ↦ a i j + b i j)
    (by intro i j; rw [ha i j, hb i j]; abel)
    (by intro i; rw [hda i, hdb i, add_zero])
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at hab
  linarith only [ha', hb', hab]

/-- The pairing with a self-dual column reads the complex complementary
coefficient sum of the two lifted terms. -/
theorem column_pair (e : Fin 4 → Plane) (J : ℂ →L[ℝ] W) (L : W →L[ℝ] ℂ)
    (h : ∀ v w, inner ℝ (J v) w = inner ℝ v (L w))
    (a : PE 2) (b c : NativeAlternating 4 2 W)
    (hb : ∀ k, b ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] =
      b ![e (pairFirst k), e (pairSecond k)])
    (hc : ∀ k, c ![e (pairFirst k), e (pairSecond k)] = J (components e a (complementaryPair k))) :
    (1 / 2 : ℝ) * (∑ k : Fin 2 → Fin 4, inner ℝ (b (fun j ↦ e (k j)))
      ((Real.sqrt 2 • ((1 / 2 : ℝ) • (J.compContinuousAlternatingMap a + c))) (fun j ↦ e (k j)))) =
        Real.sqrt 2 * qSix (components e a) (components e (view2 L b)) := by
  let U : NativeAlternating 4 2 W := Real.sqrt 2 • ((1 / 2 : ℝ) • (J.compContinuousAlternatingMap a + c))
  let t (k : Fin 6) := b ![e (pairFirst k), e (pairSecond k)]
  let x := components e a
  let y := components e (view2 L b)
  have hRead (k : Fin 6) : y k = L (t k) :=
    view2_value L b ![e (pairFirst k), e (pairSecond k)]
  have hFixed (k : Fin 6) : y (complementaryPair k) = y k := by
    rw [hRead, hRead]
    exact congrArg L (hb k)
  have hPair (k : Fin 6) (z : ℂ) : inner ℝ (t k) (J z) = inner ℝ z (y k) := by
    rw [hRead]
    exact (real_inner_comm _ _).trans (h z (t k))
  have hTuple (p : Fin 2 → Fin 4) : (fun j ↦ e (p j)) = ![e (p 0), e (p 1)] := by
    funext j
    fin_cases j <;> rfl
  have hSlot (k : Fin 6) :
      inner ℝ (t k) (U ![e (pairFirst k), e (pairSecond k)]) =
        (Real.sqrt 2 / 2) * (inner ℝ (x k) (y k) + inner ℝ (x (complementaryPair k)) (y k)) := by
    change inner ℝ (t k) (Real.sqrt 2 • ((1 / 2 : ℝ) •
      (J (x k) + c ![e (pairFirst k), e (pairSecond k)]))) = _
    rw [hc k]
    simp only [real_inner_smul_right, inner_add_right, hPair]
    ring
  have hFirst : (∑ k, inner ℝ (x k) (y k)) = qSix x y := by
    simp only [qSix, hFixed]
  have hSecond : (∑ k, inner ℝ (x (complementaryPair k)) (y k)) = qSix x y := by
    rw [qSix_comm x y, qSix]
    exact Finset.sum_congr rfl (fun _ _ ↦ real_inner_comm _ _)
  change (1 / 2 : ℝ) * (∑ k : Fin 2 → Fin 4,
    inner ℝ (b (fun j ↦ e (k j))) (U (fun j ↦ e (k j)))) = Real.sqrt 2 * qSix x y
  simp_rw [hTuple]
  rw [column_six_inner (fun i j ↦ b ![e i, e j]) (fun i j ↦ U ![e i, e j])
    (fun i j ↦ column_swap_two b (e i) (e j)) (fun i j ↦ column_swap_two U (e i) (e j))
    (fun i ↦ b.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide))
    (fun i ↦ U.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide))]
  change (∑ k : Fin 6, inner ℝ (t k) (U ![e (pairFirst k), e (pairSecond k)])) =
    Real.sqrt 2 * qSix x y
  simp_rw [hSlot]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hFirst, hSecond]
  ring

#print axioms column_pair

end Knot036.Tail
end
