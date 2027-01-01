import OffFubini036
import AxisLimit036
import SumRotation036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {n : ℕ} [NeZero n]

def sheetCombination (om : ℝ) (t x y c : ℝ) : ℝ :=
  t + x + 4 * om * (1-2*om)*y + 4 * (4*om-1)*c

def rowBase (n : ℕ) [NeZero n] (M : CurvatureArray) (b J : ℝ) : ℝ :=
  b^2 / J * clearAverage n M
def rowEuler (M : CurvatureArray) (b J : ℝ) : ℝ :=
  b^2 / J * tangentValue M
def rowNormal (n : ℕ) (M : CurvatureArray) (b J : ℝ) : ℝ :=
  b^2 / J * ((n:ℝ) * normalValue M)
def rowColour (c b : ℝ) : ℝ := b^2 * c

theorem sum_clear_surface {ell : ℕ} {om : ℝ}
    (hn : 0 < n) (ho : 0 < om) (ho' : om < 1/2) (he : (n:ℝ)*om = ell)
    (M : CurvatureArray) (F : Fin 6 → Hue) (L : ZMod n → Hue)
    (b J c : ℝ)
    (h : b ≠ 0 → 0 < J ∧ M 3 0 = M 0 3 ∧
      (∀ k, k ≠ 0 → (L k).trace - 3 = 2*Real.cos ((2*ell:ℕ) * turnAngle n k)-2) ∧
      (∀ k, k ≠ 0 → Matrix.trace (L k * F 0) =
        -8 * Real.pi * Real.sin ((2*ell:ℕ)*turnAngle n k)*(J*c))) :
    (n:ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0:ZMod n), b ^ 2 / J *
        spinAverage (-turnAngle n k) M F (L k)) =
      sheetCombination om (rowBase n M b J) (rowEuler M b J)
        (rowNormal n M b J) (rowColour c b) := by
  by_cases hb : b = 0
  · simp only [hb,sheetCombination,rowBase,rowEuler,rowNormal,rowColour,zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  obtain ⟨hJ,hm,hL,hF⟩ := h hb
  exact averaged_weighted hn ho ho' he M F L c b J hJ hm hL hF

theorem combination_integral (om : ℝ) (t x y c : Axis2 → ℝ)
    (ht : Integrable t volume) (hx : Integrable x volume)
    (hy : Integrable y volume) (hc : Integrable c volume) :
    (∫ u, sheetCombination om (t u) (x u) (y u) (c u)) =
      sheetCombination om (∫ u, t u) (∫ u, x u) (∫ u, y u) (∫ u, c u) := by
  let Y := 4*om*(1-2*om)
  let C := 4*(4*om-1)
  have hY : Integrable (fun u => Y * y u) volume := hy.const_mul Y
  have hC : Integrable (fun u => C * c u) volume := hc.const_mul C
  have h₁ : Integrable (fun u => t u + x u) volume := ht.add hx
  have h₂ : Integrable (fun u => t u + x u + 4*om*(1-2*om)*y u) volume := h₁.add hY
  dsimp only [Y] at hY
  dsimp only [C] at hC
  unfold sheetCombination
  rw [integral_add h₂ hC, integral_add h₁ hY,integral_add ht hx,
    integral_const_mul, integral_const_mul]

theorem combination_sum {ι : Type*} [Fintype ι] (om : ℝ) (t x y c : ι → ℝ) :
    (∑ i, sheetCombination om (t i) (x i) (y i) (c i)) =
      sheetCombination om (∑ i, t i) (∑ i, x i) (∑ i, y i) (∑ i, c i) := by
  simp only [sheetCombination,Finset.sum_add_distrib,Finset.mul_sum]

#print axioms sheetCombination
#print axioms rowBase
#print axioms rowEuler
#print axioms rowNormal
#print axioms rowColour
#print axioms sum_clear_surface
#print axioms combination_integral
#print axioms combination_sum
end Knot036.Chart
end
