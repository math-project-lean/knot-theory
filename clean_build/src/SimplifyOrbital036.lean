import NativeSites036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import SheetFrame036
import SourceHue036
import CartanAngles036
import OrientationScalar036
import SelectedSign036
import NeutralFourier036
import PhysicalNatural036
import FoldSheet036
import TwoCurlRows036
import RowsIntegrable036
import LinearNeutral036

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


def tangentScale (n : ℕ) : ℝ := (3 - (n:ℝ)) / (2 * n)
def normalScale (n : ℕ) (w : ℝ) : ℝ := (1 - ((n:ℝ) * (4*w-1))^2) / (2 * n)

theorem scale_identity (n : ℕ) [NeZero n] (w : ℝ) :
    tangentRatio n + 1 = tangentScale n ∧
    (4*w*(1-2*w)-normalRatio n)*n = normalScale n w := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold tangentRatio normalRatio tangentScale normalScale
  constructor <;> field_simp <;> ring

theorem scale_integer (n ell : ℕ) (w : ℝ) (h : (n:ℝ)*w = ell) :
    normalScale n w = (1 - (4*(ell:ℝ)-n)^2) / (2*n) := by
  unfold normalScale
  rw [← h]
  ring

theorem flux_identity (n : ℕ) [NeZero n] (w t m b l u v : ℝ)
    (ht : t = u) (hm : m = n*v) (hl : l = tangentRatio n * t - normalRatio n * m) :
    b + l + t + 4*w*(1-2*w)*m =
      b + tangentScale n * u + normalScale n w * v := by
  rw [hl,ht,hm,← (scale_identity n w).1,← (scale_identity n w).2]
  ring

theorem flux_defect (n : ℕ) [NeZero n] (w t m b l u v p i : ℝ)
    (ht : t = u) (hm : m = n*v) (hl : l = tangentRatio n * t - normalRatio n * m) :
    b + l + t + 4*w*(1-2*w)*(m+4*p) = 1 + i ↔
      b + tangentScale n * u + normalScale n w * v + 16*w*(1-2*w)*p = 1+i := by
  rw [← flux_identity n w t m b l u v ht hm hl]
  constructor <;> intro h <;> linarith only [h]

#print axioms tangentScale
#print axioms normalScale
#print axioms scale_identity
#print axioms scale_integer
#print axioms flux_identity
#print axioms flux_defect
end Knot036.Chart
end
