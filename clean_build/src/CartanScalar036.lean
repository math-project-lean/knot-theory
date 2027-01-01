import FormFace036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Knot036.Chart
open scoped BigOperators Matrix RealInnerProductSpace

theorem cartan_scalar (e : Fin 4 → Plane) (d : Fin 4 → ℝ) (a b v : PE 1)
    (x y : ℂ) (χ χ' : ℝ) (hy : y = b ![∑ i, d i • e i])
    (hv : ∀ j, v ![e j] = χ • a ![e j] + (χ' * d j) • x) :
    χ * (∑ j, inner ℝ (a ![e j]) (b ![e j])) =
      (∑ j, inner ℝ (v ![e j]) (b ![e j])) - χ' * inner ℝ x y := by
  let equiv := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane)
    (F := ℂ) (0 : Fin 1)
  let L := equiv.symm b
  have hRead (w : Plane) : L w = b ![w] :=
    congrArg (fun q : PE 1 => q ![w]) (equiv.apply_symm_apply b)
  have hSum : y = ∑ j, d j • b ![e j] := by
    rw [hy]
    simp only [← hRead, map_sum, map_smul]
  have hPair : inner ℝ x y = ∑ j, d j * inner ℝ x (b ![e j]) := by
    rw [hSum]
    simp only [inner_sum, real_inner_smul_right]
  have hSlot (j : Fin 4) : inner ℝ (v ![e j]) (b ![e j]) =
      χ * inner ℝ (a ![e j]) (b ![e j]) + χ' * (d j * inner ℝ x (b ![e j])) := by
    simp only [hv, inner_add_left, real_inner_smul_left, mul_assoc]
  simp only [hPair, hSlot, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

#print axioms cartan_scalar

end Knot036.Tail
end
