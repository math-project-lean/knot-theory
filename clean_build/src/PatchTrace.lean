import SeriesDiagonal
import SeriesSector
import K036SourceChartTests
import IncomingBackEnergy
import IncomingEndpointSymbol
import AddedRaw
import GaussianAtlas

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

open Set Topology MeasureTheory
open scoped ContDiff BigOperators

namespace Knot036.Chart.GaussianAtlas

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix} (r : GaussianAtlas U R b A B)

def coeff (m : ℕ) : ℝ :=
  Gaussian.integratedDiagonalCoeff volume (columnsOf r.p) (diagWeight R b) m -
    Gaussian.integratedDiagonalCoeff volume (columnsOf r.q) (diagWeight R b) m

def sector (δ : Plane → Plane) (W Z : Plane → Fibre →L[ℝ] Fibre) (h : ℝ) : ℝ :=
  sectorSum b δ W r.F (h ^ 2) - sectorSum b δ Z r.G (h ^ 2)

theorem patch_trace {G : Type*} [Fintype G] [DecidableEq G] [Zero G] (c : ℝ)
    (δ : G → Plane → Plane) (W Z : G → Plane → Fibre →L[ℝ] Fibre)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hd : ∀ g, ContinuousOn (δ g) U) (hw : ∀ g, ContinuousOn (W g) U)
    (hz : ∀ g, ContinuousOn (Z g) U)
    (hd0 : ∀ y ∈ U, δ 0 y = y)
    (hw0 : ∀ y ∈ U, ∀ v, W 0 y v = v) (hz0 : ∀ y ∈ U, ∀ v, Z 0 y v = v)
    (h : ℝ) (hh : 0 < h) :
    (∑ k, ((∫ y, rowTrace (blend c δ W) b k (r.F k) (h ^ 2) y) -
        ∫ y, rowTrace (blend c δ Z) b k (r.G k) (h ^ 2) y)) =
      c * ((∑ j ∈ Finset.range 5, r.coeff (4 - j) / h ^ j) + h * r.coeff 5 +
        ∑ g ∈ Finset.univ.erase (0 : G), r.sector (δ g) (W g) (Z g) h) := by
  have ht : 0 < h ^ 2 := pow_pos hh 2
  have hF := blend_integral r.win c δ W r.F hd hw
    (fun k => (r.tests hA hB k).1.value) (h ^ 2) ht
  have hG := blend_integral r.win c δ Z r.G hd hz
    (fun k => (r.tests hA hB k).2.value) (h ^ 2) ht
  let P := Gaussian.integratedDiagonalCoeff volume (columnsOf r.p) (diagWeight R b)
  let Q := Gaussian.integratedDiagonalCoeff volume (columnsOf r.q) (diagWeight R b)
  have hP : sectorSum b (δ 0) (W 0) r.F (h ^ 2) =
      (∑ j ∈ Finset.range 5, P (4 - j) / h ^ j) + h * P 5 :=
    (sectorSum_identity r.win (δ 0) (W 0) r.F hd0 hw0 (h ^ 2)).trans
      (diag_expansion r.win r.p r.p_continuous h hh)
  have hQ : sectorSum b (δ 0) (Z 0) r.G (h ^ 2) =
      (∑ j ∈ Finset.range 5, Q (4 - j) / h ^ j) + h * Q 5 :=
    (sectorSum_identity r.win (δ 0) (Z 0) r.G hd0 hz0 (h ^ 2)).trans
      (diag_expansion r.win r.q r.q_continuous h hh)
  have hZero : r.sector (δ 0) (W 0) (Z 0) h =
      (∑ j ∈ Finset.range 5, r.coeff (4 - j) / h ^ j) + h * r.coeff 5 := by
    rw [sector, hP, hQ]
    have hCoeff (m : ℕ) : r.coeff m = P m - Q m := rfl
    simp only [hCoeff, sub_div, Finset.sum_sub_distrib, mul_sub] <;> ring
  have hSplit : (∑ g : G, r.sector (δ g) (W g) (Z g) h) =
      r.sector (δ 0) (W 0) (Z 0) h +
        ∑ g ∈ Finset.univ.erase (0 : G), r.sector (δ g) (W g) (Z g) h :=
    (Finset.add_sum_erase Finset.univ (fun g : G => r.sector (δ g) (W g) (Z g) h)
      (Finset.mem_univ (0 : G))).symm
  rw [Finset.sum_sub_distrib, hF, hG, ← mul_sub, ← Finset.sum_sub_distrib]
  change c * (∑ g : G, r.sector (δ g) (W g) (Z g) h) = _
  rw [hSplit, hZero]

#print axioms coeff
#print axioms sector
#print axioms patch_trace

end Knot036.Chart.GaussianAtlas

end
