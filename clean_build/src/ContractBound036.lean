import SixComplex036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

namespace Knot036.Tail

open Knot036.Chart
open scoped BigOperators Matrix

theorem contract_bound (e : Fin 4 → Plane) (d : Fin 4 → ℝ) (a : PE 2)
    (hd : (∑ i, d i ^ 2) = 1) (j : Fin 4) :
    ‖a ![∑ i, d i • e i, e j]‖ ^ 2 ≤ 2 * ∑ k, ‖components e a k‖ ^ 2 := by
  classical
  have hLin : a ![∑ i, d i • e i, e j] = ∑ i, d i • a ![e i, e j] := by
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
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [A.map_update_smul, hu] <;> rfl
  have hNorm :
      ‖∑ i, d i • a ![e i, e j]‖ ≤ ∑ i, |d i| * ‖a ![e i, e j]‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      (norm_sum_le Finset.univ (fun i : Fin 4 => d i • a ![e i, e j]))
  have hColumn : ‖a ![∑ i, d i • e i, e j]‖ ^ 2 ≤ ∑ i, ‖a ![e i, e j]‖ ^ 2 := by
    rw [hLin]
    calc
      _ ≤ (∑ i, |d i| * ‖a ![e i, e j]‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      _ ≤ (∑ i, |d i| ^ 2) * (∑ i, ‖a ![e i, e j]‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |d i|) (fun i => ‖a ![e i, e j]‖)
      _ = _ := by simp only [sq_abs, hd, one_mul]
  let slots : (Fin 2 → Fin 4) ≃ (Fin 4 × Fin 4) :=
    ⟨fun k => (k 1, k 0), fun p => ![p.2, p.1],
      by intro k; funext i; fin_cases i <;> rfl,
      by intro p; rfl⟩
  have hWhole : (∑ p : Fin 2 → Fin 4, ‖a (fun i => e (p i))‖ ^ 2) =
      ∑ l : Fin 4, ∑ i : Fin 4, ‖a ![e i, e l]‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun l i => ‖a ![e i, e l]‖ ^ 2)]
    apply Fintype.sum_equiv slots
    intro p
    have hTuple : (fun i => e (p i)) = ![e (p 0), e (p 1)] := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (fun w : Fin 2 → Plane => ‖a w‖ ^ 2) hTuple
  have hEnergy := components_energy e a
  rw [hWhole] at hEnergy
  calc
    _ ≤ ∑ i, ‖a ![e i, e j]‖ ^ 2 := hColumn
    _ ≤ ∑ l : Fin 4, ∑ i : Fin 4, ‖a ![e i, e l]‖ ^ 2 :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun i _ => sq_nonneg ‖a ![e i, e l]‖))
        (Finset.mem_univ j)
    _ = _ := by linarith only [hEnergy]

#print axioms contract_bound

end Knot036.Tail
end
