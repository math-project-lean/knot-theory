import KnotHolonomy.Dots.Development.ImmersedCobordism.RealTwoFormPairs

/-! # Actual alternating wedge of two real two-covectors

The six signed shuffles fix the normalization. Alternation, multilinearity and
continuity are proved, so the result is a genuine continuous four-covector.
-/
noncomputable section
open Set Function
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]

def realTwoFormWedgeValue (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V) : ℝ :=
  A ![v 0,v 1] * B ![v 2,v 3] - A ![v 0,v 2] * B ![v 1,v 3] +
    A ![v 0,v 3] * B ![v 1,v 2] + A ![v 2,v 3] * B ![v 0,v 1] -
      A ![v 1,v 3] * B ![v 0,v 2] + A ![v 1,v 2] * B ![v 0,v 3]

theorem realTwoFormWedgeValue_zero_of_lt (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V)
    (i j : Fin 4) (hv : v i = v j) (hij : i < j) : realTwoFormWedgeValue A B v = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · change v (0 : Fin 4) = v (1 : Fin 4) at hv
    simp only [realTwoFormWedgeValue, hv, realTwoForm_same]
    ring
  · change v (0 : Fin 4) = v (2 : Fin 4) at hv
    simp only [realTwoFormWedgeValue, hv, realTwoForm_same]
    rw [realTwoForm_swap A (v 1) (v 2), realTwoForm_swap B (v 1) (v 2)]
    ring
  · change v (0 : Fin 4) = v (3 : Fin 4) at hv
    simp only [realTwoFormWedgeValue, hv, realTwoForm_same]
    rw [realTwoForm_swap A (v 1) (v 3), realTwoForm_swap A (v 2) (v 3),
      realTwoForm_swap B (v 1) (v 3), realTwoForm_swap B (v 2) (v 3)]
    ring
  · change v (1 : Fin 4) = v (2 : Fin 4) at hv
    simp only [realTwoFormWedgeValue, hv, realTwoForm_same]
    ring
  · change v (1 : Fin 4) = v (3 : Fin 4) at hv
    simp only [realTwoFormWedgeValue, hv, realTwoForm_same]
    rw [realTwoForm_swap A (v 2) (v 3), realTwoForm_swap B (v 2) (v 3)]
    ring
  · change v (2 : Fin 4) = v (3 : Fin 4) at hv
    simp only [realTwoFormWedgeValue, hv, realTwoForm_same]
    ring

theorem realTwoFormWedgeValue_continuous (A B : V [⋀^Fin 2]→L[ℝ] ℝ) :
    Continuous (realTwoFormWedgeValue A B) :=
  (((((realTwoForm_pair_continuous A 0 1).mul (realTwoForm_pair_continuous B 2 3)).sub
      ((realTwoForm_pair_continuous A 0 2).mul (realTwoForm_pair_continuous B 1 3))).add
        ((realTwoForm_pair_continuous A 0 3).mul (realTwoForm_pair_continuous B 1 2))).add
          ((realTwoForm_pair_continuous A 2 3).mul (realTwoForm_pair_continuous B 0 1))).sub
            ((realTwoForm_pair_continuous A 1 3).mul (realTwoForm_pair_continuous B 0 2)) |>.add
              ((realTwoForm_pair_continuous A 1 2).mul (realTwoForm_pair_continuous B 0 3))


theorem realTwoFormWedgeValue_add (A B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 4 → V) (i : Fin 4) (x y : V) :
    realTwoFormWedgeValue A B (Function.update v i (x + y)) =
      realTwoFormWedgeValue A B (Function.update v i x) + realTwoFormWedgeValue A B (Function.update v i y) := by
  fin_cases i <;> dsimp only <;> simp [realTwoFormWedgeValue, realTwoForm_add_left, realTwoForm_add_right] <;> ring

theorem realTwoFormWedgeValue_smul (A B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 4 → V) (i : Fin 4) (c : ℝ) (x : V) :
    realTwoFormWedgeValue A B (Function.update v i (c • x)) =
      c * realTwoFormWedgeValue A B (Function.update v i x) := by
  fin_cases i <;> dsimp only <;> simp [realTwoFormWedgeValue, realTwoForm_smul_left,
    realTwoForm_smul_right] <;> ring

def realTwoFormWedge (A B : V [⋀^Fin 2]→L[ℝ] ℝ) : V [⋀^Fin 4]→L[ℝ] ℝ where
  toContinuousMultilinearMap :=
    { toMultilinearMap := MultilinearMap.mk' (realTwoFormWedgeValue A B)
        (realTwoFormWedgeValue_add A B) (realTwoFormWedgeValue_smul A B)
      cont := realTwoFormWedgeValue_continuous A B }
  map_eq_zero_of_eq' v i j hv hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact realTwoFormWedgeValue_zero_of_lt A B v i j hv hlt
    · exact realTwoFormWedgeValue_zero_of_lt A B v j i hv.symm hgt

theorem realTwoFormWedge_apply (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V) :
    realTwoFormWedge A B v =
      A ![v 0,v 1] * B ![v 2,v 3] - A ![v 0,v 2] * B ![v 1,v 3] +
        A ![v 0,v 3] * B ![v 1,v 2] + A ![v 2,v 3] * B ![v 0,v 1] -
          A ![v 1,v 3] * B ![v 0,v 2] + A ![v 1,v 2] * B ![v 0,v 3] := rfl

theorem realTwoFormWedge_self (A : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V) :
    realTwoFormWedge A A v = 2 *
      (A ![v 0,v 1] * A ![v 2,v 3] - A ![v 0,v 2] * A ![v 1,v 3] + A ![v 0,v 3] * A ![v 1,v 2]) := by
  rw [realTwoFormWedge_apply]
  ring

theorem realTwoFormWedge_comp {W : Type*} [AddCommGroup W] [TopologicalSpace W] [Module ℝ W]
    (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (realTwoFormWedge A B).compContinuousLinearMap L =
      realTwoFormWedge (A.compContinuousLinearMap L) (B.compContinuousLinearMap L) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, realTwoFormWedge_apply,
    Function.comp_apply, realLinearMap_pair]

theorem realTwoFormWedge_zero_left (B : V [⋀^Fin 2]→L[ℝ] ℝ) : realTwoFormWedge 0 B = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [realTwoFormWedge_apply]

theorem realTwoFormWedge_zero_right (A : V [⋀^Fin 2]→L[ℝ] ℝ) : realTwoFormWedge A 0 = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [realTwoFormWedge_apply]

end KnotHolonomy.Dots.Development.ImmersedCobordism
