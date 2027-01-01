import CartanSix036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

namespace Knot036.Tail

open Knot036.Chart
open KnotHolonomy.FullContracts20261013.ASDGeometry
open scoped BigOperators Matrix RealInnerProductSpace

theorem cartan_scale (e : Fin 4 → Plane) (d : Fin 4 → ℝ) (a : PE 2) (b : PE 1)
    (v w : PE 2) (η χ : ℝ)
    (ha : ∀ k, components e a (complementaryPair k) = (-1 : ℝ) • components e a k)
    (hw : ∀ i j, w ![e i, e j] =
      η • v ![e i, e j] + ((χ * d i) • b ![e j] - (χ * d j) • b ![e i])) :
    χ * (∑ j, inner ℝ (a ![∑ i, d i • e i, e j]) (b ![e j])) =
      η * qSix (components e v) (components e a) - qSix (components e w) (components e a) := by
  have hWedge (i j : Fin 4) : (w - η • v) ![e i, e j] =
      d i • (χ • b) ![e j] - d j • (χ • b) ![e i] := by
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, hw i j]
    simp [ContinuousAlternatingMap.smul_apply, mul_assoc, mul_comm χ]
  have hPair : qSix (components e (w - η • v)) (components e a) =
      qSix (components e w) (components e a) - η * qSix (components e v) (components e a) := by
    simp only [qSix, components, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, inner_sub_left, real_inner_smul_left,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h := cartan_six e d a (χ • b) (w - η • v) ha hWedge
  rw [qSix_comm (components e a) (components e (w - η • v)), hPair] at h
  simp only [ContinuousAlternatingMap.smul_apply, real_inner_smul_right, ← Finset.mul_sum] at h
  calc
    _ = -(qSix (components e w) (components e a) -
        η * qSix (components e v) (components e a)) := h
    _ = _ := by ring

#print axioms cartan_scale

end Knot036.Tail
end
