import BlockJet
import SkewSum

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open scoped ContDiff Matrix

namespace Knot036.Chart

open Gaussian

private theorem skew_determined (M N : Fin 4 → Fin 4 → Hue)
    (hM : ∀ j k, M j k = -M k j) (hN : ∀ j k, N j k = -N k j)
    (hRead : ∀ p, M (diracPairFirst p) (diracPairSecond p) =
      N (diracPairFirst p) (diracPairSecond p)) (j k : Fin 4) :
    M j k = N j k := by
  have hDiag (l : Fin 4) : M l l = N l l := by
    apply Matrix.ext
    intro a b
    have hm := congrArg (fun X : Hue => X a b) (hM l l)
    have hn := congrArg (fun X : Hue => X a b) (hN l l)
    simp only [Matrix.neg_apply] at hm hn
    linarith
  have hSwap (p : Fin 6) : M (diracPairSecond p) (diracPairFirst p) =
      N (diracPairSecond p) (diracPairFirst p) := by
    rw [hM (diracPairSecond p) (diracPairFirst p),
      hN (diracPairSecond p) (diracPairFirst p), hRead p]
  fin_cases j <;> fin_cases k <;> first
    | exact hDiag _
    | exact hRead 0
    | exact hRead 1
    | exact hRead 2
    | exact hRead 3
    | exact hRead 4
    | exact hRead 5
    | exact hSwap 0
    | exact hSwap 1
    | exact hSwap 2
    | exact hSwap 3
    | exact hSwap 4
    | exact hSwap 5

theorem local_atCurvature {U : Set Plane} (C : Connection RGB) (hU : IsOpen U)
    (hc : ContDiffOn ℝ ∞ C U) (hsk : ∀ z ∈ U, ∀ v, (C z v).adjoint = -C z v)
    (y : Plane) (hy : y ∈ U) (R : Frame4) (F : Fin 6 → Hue)
    (hF : ∀ p, colourMatrix
      (connectionField C y (R (unit (diracPairFirst p))) (R (unit (diracPairSecond p)))) = F p) :
    atCurvature (localForm C y R) F := by
  let M (j k : Fin 4) : Hue :=
    colourMatrix (connectionField C y (R (unit j)) (R (unit k)))
  let N (j k : Fin 4) : Hue := Matrix.of (skewSix F j k)
  have hSkew (v w : Plane) : connectionField C y v w = -connectionField C y w v := by
    unfold connectionField
    abel
  have hM (j k : Fin 4) : M j k = -M k j := by
    dsimp only [M]
    rw [hSkew (R (unit j)) (R (unit k)), colourMatrix_neg]
  have hN (j k : Fin 4) : N j k = -N k j := by
    apply Matrix.ext
    intro a b
    exact skewSix_skew F j k a b
  have hRead (p : Fin 6) : M (diracPairFirst p) (diracPairSecond p) =
      N (diracPairFirst p) (diracPairSecond p) := by
    have hNRead : N (diracPairFirst p) (diracPairSecond p) = F p :=
      Matrix.ext (skewSix_read F p)
    exact (hF p).trans hNRead.symm
  obtain ⟨h0, hD⟩ := local_value C hU hc hsk y hy R
  refine ⟨h0, ?_⟩
  intro j k
  rw [hD j k, colourMatrix_smul]
  exact congrArg (fun X : Hue => (1 / 2 : ℝ) • X) (skew_determined M N hM hN hRead j k)

#print axioms local_atCurvature

end Knot036.Chart
