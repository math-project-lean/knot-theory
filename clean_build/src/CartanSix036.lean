import PairBound036
import SixComplex036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000

namespace Knot036.Tail

open Function Knot036.Chart
open scoped BigOperators Matrix RealInnerProductSpace
open KnotHolonomy.FullContracts20261013.ASDGeometry

/-- For an anti-self-dual two-form, contraction against a one-form is
the negative six-component pairing with its wedge by the coefficient. -/
theorem cartan_six (e : Fin 4 → Plane) (d : Fin 4 → ℝ) (a : PE 2) (b : PE 1) (w : PE 2)
    (ha : ∀ k, components e a (complementaryPair k) = (-1 : ℝ) • components e a k)
    (hw : ∀ i j, w ![e i, e j] = d i • b ![e j] - d j • b ![e i]) :
    (∑ j, inner ℝ (a ![∑ i, d i • e i, e j]) (b ![e j])) =
      -qSix (components e a) (components e w) := by
  classical
  have hLin (j : Fin 4) : a ![∑ i, d i • e i, e j] =
      ∑ i, d i • a ![e i, e j] := by
    let q : Fin 2 → Plane := ![0, e j]
    let A := a.toAlternatingMap.toMultilinearMap
    have hu (x : Plane) : Function.update q 0 x = ![x, e j] := by
      funext i
      fin_cases i <;> simp [q, Function.update]
    calc
      _ = A (Function.update q 0 (∑ i, d i • e i)) := by rw [hu] <;> rfl
      _ = ∑ i, A (Function.update q 0 (d i • e i)) :=
        A.map_update_sum Finset.univ 0 (fun i => d i • e i) q
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [A.map_update_smul, hu] <;> rfl
  have hDiag (i : Fin 4) : a ![e i, e i] = 0 :=
    a.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hSwap (i j : Fin 4) : a ![e j, e i] = -a ![e i, e j] := by
    have h := a.toAlternatingMap.map_swap ![e i, e j] (by decide : (0 : Fin 2) ≠ 1)
    convert h using 1
    apply congrArg a
    funext k
    fin_cases k <;> rfl
  have hW (i j : Fin 4) :
      inner ℝ (a ![e i, e j]) (w ![e i, e j]) =
        d i * inner ℝ (a ![e i, e j]) (b ![e j]) -
          d j * inner ℝ (a ![e i, e j]) (b ![e i]) := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hq : -qSix (components e a) (components e w) =
      ∑ k, inner ℝ (components e a k) (components e w k) := by
    rw [qSix_comm]
    simp only [qSix, ha, neg_one_smul, inner_neg_right, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl (fun k _ => real_inner_comm _ _)
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4, d i * inner ℝ (a ![e i, e j]) (b ![e j]) := by
      simp only [hLin, _root_.sum_inner, real_inner_smul_left]
    _ = ∑ k, inner ℝ (components e a k) (components e w k) := by
      simp only [components, hW]
      norm_num [Fin.sum_univ_succ, pairFirst, pairSecond] <;>
        simp only [hDiag, hSwap 0 1, hSwap 0 2, hSwap 0 3,
          hSwap 1 2, hSwap 1 3, hSwap 2 3, inner_zero_left, inner_neg_left,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im] <;> ring
    _ = _ := hq.symm

#print axioms cartan_six

end Knot036.Tail
