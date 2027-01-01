import FrameJacobian036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306

private theorem tangent_components (v : Plane) (hv₂ : v 2 = 0) (hv₃ : v 3 = 0) :
    v = v 0 • unit 0 + v 1 • unit 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, hv₂, hv₃]

private theorem tangent_update_first (x y v : Plane) :
    Function.update (![x,y] : Fin 2 → Plane) 0 v = ![v,y] := by
  funext i
  fin_cases i
  · change Function.update (![x,y] : Fin 2 → Plane) 0 v 0 = v
    simp
  · change Function.update (![x,y] : Fin 2 → Plane) 0 v 1 = y
    simp

private theorem tangent_update_second (x y v : Plane) :
    Function.update (![x,y] : Fin 2 → Plane) 1 v = ![x,v] := by
  funext i
  fin_cases i
  · change Function.update (![x,y] : Fin 2 → Plane) 1 v 0 = x
    simp
  · change Function.update (![x,y] : Fin 2 → Plane) 1 v 1 = v
    simp

theorem tangent_area {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : NativeAlternating 4 2 E) (v w : Plane)
    (hv₂ : v 2 = 0) (hv₃ : v 3 = 0) (hw₂ : w 2 = 0) (hw₃ : w 3 = 0) :
    T ![v,w] = (v 0 * w 1 - v 1 * w 0) • T ![unit 0,unit 1] := by
  have hAdd₀ (x x' y : Plane) : T ![x + x',y] = T ![x,y] + T ![x',y] := by
    simpa only [tangent_update_first] using T.map_update_add (![x,y] : Fin 2 → Plane) 0 x x'
  have hAdd₁ (x y y' : Plane) : T ![x,y + y'] = T ![x,y] + T ![x,y'] := by
    simpa only [tangent_update_second] using T.map_update_add (![x,y] : Fin 2 → Plane) 1 y y'
  have hScale₀ (r : ℝ) (x y : Plane) : T ![r • x,y] = r • T ![x,y] := by
    simpa only [tangent_update_first] using T.map_update_smul (![x,y] : Fin 2 → Plane) 0 r x
  have hScale₁ (r : ℝ) (x y : Plane) : T ![x,r • y] = r • T ![x,y] := by
    simpa only [tangent_update_second] using T.map_update_smul (![x,y] : Fin 2 → Plane) 1 r y
  have hDiag (x : Plane) : T ![x,x] = 0 :=
    T.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hSwap : T ![unit 1,unit 0] = -T ![unit 0,unit 1] := by
    have h := T.toAlternatingMap.map_swap ![unit 0,unit 1] (by decide : (0 : Fin 2) ≠ 1)
    convert h using 1
    apply congrArg T
    funext i
    fin_cases i <;> rfl
  calc
    T ![v,w] = T ![v 0 • unit 0 + v 1 • unit 1, w 0 • unit 0 + w 1 • unit 1] :=
      congrArg₂ (fun x y : Plane => T ![x,y]) (tangent_components v hv₂ hv₃)
        (tangent_components w hw₂ hw₃)
    _ = _ := by
      rw [sub_smul, sub_eq_add_neg]
      simp only [hAdd₀, hAdd₁, hScale₀, hScale₁, hDiag, hSwap, smul_zero,
        zero_add, add_zero, smul_neg, smul_smul]

theorem tangent_area_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : NativeAlternating 4 2 E) (R : Frame4) (a : ℝ) (ha : axisFrame R a) :
    T ![R (unit 0),R (unit 1)] = axisDet R • T ![unit 0,unit 1] := by
  obtain ⟨_, _, _, hv₂, hv₃, hw₂, hw₃⟩ := ha
  simpa only [axisDet] using tangent_area T (R (unit 0)) (R (unit 1)) hv₂ hv₃ hw₂ hw₃

#print axioms tangent_area
#print axioms tangent_area_frame

end Knot036.Chart
