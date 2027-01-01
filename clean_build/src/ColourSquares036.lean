import ViewColour036
import SixComplex036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace Knot036.Tail

open scoped BigOperators Matrix RealInnerProductSpace
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable (A B : W →L[ℝ] ℂ)
  (h : ∀ v w, inner ℝ v w = inner ℝ (A v) (A w) + inner ℝ (B v) (B w))

include h

theorem split_inner_zero (v : W) (hA : A v = 0) (hB : B v = 0) : v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simpa only [hA, hB, inner_zero_left, add_zero] using h v v

theorem split_one (R : Frame4) (s : NativeOrdered 4 1 W) :
    (∑ j, ‖s ![frameVector R j]‖ ^ 2) =
      (∑ j, ‖view1 A s ![frameVector R j]‖ ^ 2) +
        ∑ j, ‖view1 B s ![frameVector R j]‖ ^ 2 := by
  calc
    _ = ∑ j, (‖view1 A s ![frameVector R j]‖ ^ 2 + ‖view1 B s ![frameVector R j]‖ ^ 2) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simpa only [view1_value, real_inner_self_eq_norm_sq] using
        h (s ![frameVector R j]) (s ![frameVector R j])
    _ = _ := by rw [Finset.sum_add_distrib]

theorem split_two (R : Frame4) (s : W × NativeAlternating 4 2 W) :
    ‖s.1‖ ^ 2 + (1 / 2 : ℝ) * (∑ k : Fin 2 → Fin 4,
      inner ℝ (s.2 (fun j => frameVector R (k j))) (s.2 (fun j => frameVector R (k j)))) =
      ‖A s.1‖ ^ 2 + ‖B s.1‖ ^ 2 +
        (∑ k, ‖components (frameVector R) (view2 A s.2) k‖ ^ 2) +
        ∑ k, ‖components (frameVector R) (view2 B s.2) k‖ ^ 2 := by
  let v (k : Fin 2 → Fin 4) : Fin 2 → Plane := fun j => frameVector R (k j)
  have hScalar : ‖s.1‖ ^ 2 = ‖A s.1‖ ^ 2 + ‖B s.1‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using h s.1 s.1
  have hSlots : (∑ k, inner ℝ (s.2 (v k)) (s.2 (v k))) =
      (∑ k, ‖view2 A s.2 (v k)‖ ^ 2) + ∑ k, ‖view2 B s.2 (v k)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [view2_value, real_inner_self_eq_norm_sq] using h (s.2 (v k)) (s.2 (v k))
  have hA : (1 / 2 : ℝ) * (∑ k, ‖view2 A s.2 (v k)‖ ^ 2) =
      ∑ k, ‖components (frameVector R) (view2 A s.2) k‖ ^ 2 :=
    components_energy (frameVector R) (view2 A s.2)
  have hB : (1 / 2 : ℝ) * (∑ k, ‖view2 B s.2 (v k)‖ ^ 2) =
      ∑ k, ‖components (frameVector R) (view2 B s.2) k‖ ^ 2 :=
    components_energy (frameVector R) (view2 B s.2)
  change ‖s.1‖ ^ 2 + (1 / 2 : ℝ) * (∑ k, inner ℝ (s.2 (v k)) (s.2 (v k))) = _
  rw [hScalar, hSlots, mul_add, hA, hB] <;> abel

theorem split_one_zero (s : NativeOrdered 4 1 W)
    (hA : view1 A s = 0) (hB : view1 B s = 0) : s = 0 := by
  apply ContinuousMultilinearMap.ext
  intro u
  change s u = 0
  apply split_inner_zero A B h (s u)
  · exact (view1_value A s u).symm.trans (congrArg (fun t : PE 1 => t u) hA)
  · exact (view1_value B s u).symm.trans (congrArg (fun t : PE 1 => t u) hB)

theorem split_two_zero (s : NativeAlternating 4 2 W)
    (hA : view2 A s = 0) (hB : view2 B s = 0) : s = 0 := by
  apply ContinuousAlternatingMap.ext
  intro u
  change s u = 0
  apply split_inner_zero A B h (s u)
  · exact (view2_value A s u).symm.trans (congrArg (fun t : PE 2 => t u) hA)
  · exact (view2_value B s u).symm.trans (congrArg (fun t : PE 2 => t u) hB)

#print axioms split_inner_zero
#print axioms split_one
#print axioms split_two
#print axioms split_one_zero
#print axioms split_two_zero

end Knot036.Tail
end
