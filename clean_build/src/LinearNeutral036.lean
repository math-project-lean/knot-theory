import K036IncomingRetainedTensor
import K036HomComponents
import K036CylinderIncoming
import TargetBackBound
import CapClosedOutside
import IncomingCapGap
import PhysicalMixed
import DualColumn
import RetainedClosedGap
import DeckIdentity
import PhysicalDeck036
import PatchDensity
import OriginalTerm036
import SheetOrbit036
import NeutralSpin036
import RawDensity036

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


def tangentRatio (n : ℕ) : ℝ := -3/2 * (1-(n:ℝ)⁻¹)
def normalRatio (n : ℕ) : ℝ := 1/2 * (1-((n:ℝ)^2)⁻¹)

theorem neutral_linear_row {n : ℕ} [NeZero n] (hn : 0 < n)
    (hs : (∑ k ∈ Finset.univ.erase (0 : ZMod n), (Real.sin (turnAngle n k / 2)^2)⁻¹)
      = ((n:ℝ)^2-1)/3)
    (M : CurvatureArray) (b J : ℝ) (hm : b ≠ 0 → M 3 0 = M 0 3) :
    rowBase n M b J = tangentRatio n * rowEuler M b J - normalRatio n * rowNormal n M b J := by
  by_cases hb : b = 0
  · rw [hb]
    simp [rowBase,rowEuler,rowNormal]
  unfold rowBase rowEuler rowNormal tangentRatio normalRatio
  rw [neutral_clear hn M (hm hb) hs]
  ring

theorem linear_neutral_sum {ι : Type*} [Fintype ι] (r s : ℝ)
    (f g h : ι → Axis2 → ℝ)
    (hi : ∀ l, Integrable (g l) volume ∧ Integrable (h l) volume)
    (he : ∀ l u, f l u = r * g l u - s * h l u) :
    (∑ l, ∫ u, f l u) = r * (∑ l, ∫ u, g l u) - s * (∑ l, ∫ u, h l u) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [show f l = (fun u => r * g l u - s * h l u) from funext (he l)]
  rw [integral_sub ((hi l).1.const_mul r) ((hi l).2.const_mul s),
    integral_const_mul,integral_const_mul]

#print axioms tangentRatio
#print axioms normalRatio
#print axioms neutral_linear_row
#print axioms linear_neutral_sum
end Knot036.Chart
end
