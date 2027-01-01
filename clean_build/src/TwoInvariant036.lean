import FrameVolume036
import OneInvariant036
import CapColour036
import SixComplex036
import LocalOrthogonal036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

namespace Knot036.Tail

open Knot036.Chart
open scoped BigOperators Matrix RealInnerProductSpace

private theorem ordered_slot_sum (e : Fin 4 → Plane) (a : PE 2) :
    (∑ p : Fin 2 → Fin 4, ‖a (fun i ↦ e (p i))‖ ^ 2) =
      ∑ i, ∑ j, ‖a ![e i, e j]‖ ^ 2 := by
  let slots : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun p ↦ (p 0, p 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := by
        intro p
        funext i
        fin_cases i <;> rfl
      right_inv := by
        intro q
        rfl }
  calc
    _ = ∑ q : Fin 4 × Fin 4, ‖a ![e q.1, e q.2]‖ ^ 2 := by
      refine Fintype.sum_equiv slots _ _ (fun p ↦ ?_)
      have hp : (fun i ↦ e (p i)) = ![e (p 0), e (p 1)] := by
        funext i
        fin_cases i <;> rfl
      exact congrArg (fun v : Fin 2 → Plane ↦ ‖a v‖ ^ 2) hp
    _ = _ := Fintype.sum_prod_type _

private theorem curry_slot_apply (a : PE 2) (v w : Plane) :
    (a.curryLeft v) ![w] = a ![v, w] := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]

private theorem reverse_slot_norm (a : PE 2) (v w : Plane) :
    ‖a ![v, w]‖ ^ 2 = ‖a ![w, v]‖ ^ 2 := by
  have hs : a ![v, w] = -a ![w, v] := by
    have he := a.toAlternatingMap.map_swap ![w, v] (by decide : (0 : Fin 2) ≠ 1)
    convert he using 1
    apply congrArg a
    funext i
    fin_cases i <;> rfl
  rw [hs, norm_neg]

theorem two_invariant (a c : PE 2) (R S : Frame4) (L : Plane →L[ℝ] Plane) (g : Metric4)
    (h : ∀ i j, g (frameVector S i) (frameVector S j) = if i = j then 1 else 0)
    (k : ∀ i j, g (L (frameVector R i)) (L (frameVector R j)) = if i = j then 1 else 0)
    (ha : ∀ v w, a ![v, w] = c ![L v, L w]) :
    (∑ k, ‖components (frameVector R) a k‖ ^ 2) =
      ∑ k, ‖components (frameVector S) c k‖ ^ 2 := by
  have hRow (i : Fin 4) :
      (∑ j, ‖a ![frameVector R i, frameVector R j]‖ ^ 2) =
        ∑ j, ‖c ![L (frameVector R i), frameVector S j]‖ ^ 2 := by
    let u := a.curryLeft (frameVector R i)
    let v := c.curryLeft (L (frameVector R i))
    have huv (w : Plane) : u ![w] = v ![L w] := by
      simpa only [u, v, curry_slot_apply] using ha (frameVector R i) w
    simpa only [real_inner_self_eq_norm_sq, u, v, curry_slot_apply] using
      one_invariant u u v v R S L g h k huv huv
  have hCol (j : Fin 4) :
      (∑ i, ‖c ![L (frameVector R i), frameVector S j]‖ ^ 2) =
        ∑ i, ‖c ![frameVector S i, frameVector S j]‖ ^ 2 := by
    let b : PE 1 := c.curryLeft (frameVector S j)
    let p : PE 1 := b.compContinuousLinearMap L
    have hp (v : Plane) : p ![v] = b ![L v] := by
      have hv : (fun n : Fin 1 ↦ L (![v] n)) = ![L v] := by
        funext n
        fin_cases n <;> rfl
      change b (fun n : Fin 1 ↦ L (![v] n)) = b ![L v]
      rw [hv]
    calc
      _ = ∑ i, ‖c ![frameVector S j, L (frameVector R i)]‖ ^ 2 :=
        Finset.sum_congr rfl (fun i _ ↦ reverse_slot_norm c _ _)
      _ = ∑ i, ‖c ![frameVector S j, frameVector S i]‖ ^ 2 := by
        simpa only [real_inner_self_eq_norm_sq, hp, b, curry_slot_apply] using
          one_invariant p p b b R S L g h k hp hp
      _ = _ := Finset.sum_congr rfl (fun i _ ↦ reverse_slot_norm c _ _)
  have hTotal :
      (∑ i, ∑ j, ‖a ![frameVector R i, frameVector R j]‖ ^ 2) =
        ∑ i, ∑ j, ‖c ![frameVector S i, frameVector S j]‖ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ‖c ![L (frameVector R i), frameVector S j]‖ ^ 2 :=
        Finset.sum_congr rfl (fun i _ ↦ hRow i)
      _ = ∑ j, ∑ i, ‖c ![L (frameVector R i), frameVector S j]‖ ^ 2 := Finset.sum_comm
      _ = ∑ j, ∑ i, ‖c ![frameVector S i, frameVector S j]‖ ^ 2 :=
        Finset.sum_congr rfl (fun j _ ↦ hCol j)
      _ = _ := Finset.sum_comm
  rw [← components_energy (frameVector R) a, ← components_energy (frameVector S) c,
    ordered_slot_sum (frameVector R) a, ordered_slot_sum (frameVector S) c, hTotal]

#print axioms two_invariant

end Knot036.Tail
end
