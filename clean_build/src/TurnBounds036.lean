import LocalPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2150000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart

def coneBound (α B M : ℝ) : ℝ := (|α|+M)*(B+B)+4*M
def attenuate (u : Plane) : ℝ := Real.exp (-‖u‖^2/8)
def gauss4 (u : Plane) : ℝ := Real.exp (-‖u‖^2/4)

theorem coneBound_pos (α B M : ℝ) (hb : 0 < B) (hm : 0 < M) : 0 < coneBound α B M := by
  unfold coneBound
  positivity

theorem cone_bound (α B M : ℝ) (hb : 0 < B) (hm : 0 < M) (n u : Plane) :
    let v := 1 + ‖n‖
    let e := gauss4 u
    let G := attenuate u
    |e * α| * (B*v^2 + B*v^2) + M*v*G * (B*v^2 + B*v^2) + 4*(M*G)
      ≤ coneBound α B M * v^3 * G := by
  dsimp only
  have hG : 0 < attenuate u := Real.exp_pos _
  have he : 0 < gauss4 u := Real.exp_pos _
  have heG : gauss4 u ≤ attenuate u := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u‖])
  have h₁ : 1 ≤ 1+‖n‖ := le_add_of_nonneg_right (norm_nonneg _)
  let v := 1 + ‖n‖
  let G := attenuate u
  have hv : 0 < v := by unfold v; positivity
  have he' : |gauss4 u * α| ≤ |α| * v*G := by
    rw [abs_mul,abs_of_pos he,mul_comm]
    exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) h₁) heG he.le (by positivity)
  have hN : 4*(M*G) ≤ 4*(M*v^3*G) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm.le (one_le_pow₀ h₁)) hG.le
  refine (add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_right he' (by positivity :
      0 ≤ B*v^2 + B*v^2)) (M*v*G*(B*v^2+B*v^2))) hN).trans ?_
  unfold coneBound
  dsimp only [v,G]
  exact le_of_eq (by ring)

theorem coarse_bound {h δ M G A : ℝ} (n : Plane)
    (hh : 0 < h) (hd : 0 < δ) (hm : 0 < M) (hg : 0 < G)
    (hl : δ ≤ h * ‖n‖) (ha : |A| ≤ 6 * (M*G)) :
    |A / h^2| ≤ (6 * M / δ^2) * (1+‖n‖)^3 * G := by
  rw [abs_div,abs_of_pos (sq_pos_of_pos hh),div_le_iff₀ (sq_pos_of_pos hh)]
  have he : δ^2 ≤ h^2 * (1 + ‖n‖)^3 := by
    have hu := pow_le_pow_left₀ hd.le hl 2
    rw [mul_pow] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg n) (by linarith : ‖n‖ ≤ 1+‖n‖) 2).trans
      (pow_le_pow_right₀ (by simpa using norm_nonneg n) (by decide : 2 ≤ 3))
  calc
    _ ≤ 6 * (M*G) := ha
    _ = (6*M / δ^2 * G) * δ^2 := by field_simp
    _ ≤ (6*M / δ^2 * G) * (h^2 * (1 + ‖n‖)^3) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

#print axioms coneBound
#print axioms attenuate
#print axioms gauss4
#print axioms coneBound_pos
#print axioms cone_bound
#print axioms coarse_bound
end Knot036.Chart
end
