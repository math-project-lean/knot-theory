import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Prod

/-! Generic bounded-ball graph bookkeeping, before native specialization. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def graphFirstProjection (S : Submodule ℝ (H × H)) : S →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H H).comp S.subtypeL

theorem graphFirstProjection_image_unitBall_subset
    (S : Submodule ℝ (H × H)) (i L : D →L[ℝ] H) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ u : D, (i u, L u) ∈ S)
    (hb : ∀ u : D, max ‖i u‖ ‖L u‖ ≤ C * ‖u‖) :
    i '' Metric.closedBall 0 1 ⊆ graphFirstProjection S '' Metric.closedBall 0 C := by
  rintro x ⟨u, hu, rfl⟩
  let v : S := ⟨(i u, L u), hp u⟩
  refine ⟨v, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  change max ‖i u‖ ‖L u‖ ≤ C
  calc
    _ ≤ C * ‖u‖ := hb u
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hu hC
    _ = C := mul_one _

theorem graphFirstProjection_compact_transfer
    (S : Submodule ℝ (H × H)) (i L : D →L[ℝ] H) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ u : D, (i u, L u) ∈ S)
    (hb : ∀ u : D, max ‖i u‖ ‖L u‖ ≤ C * ‖u‖)
    (hc : IsCompactOperator (graphFirstProjection S)) : IsCompactOperator i := by
  obtain ⟨T, hT, hsub⟩ := hc.image_closedBall_subset_compact C
  apply (isCompactOperator_iff_image_closedBall_subset_compact i.toLinearMap
    (show (0 : ℝ) < 1 by norm_num)).mpr
  exact ⟨T, hT, (graphFirstProjection_image_unitBall_subset S i L C hC hp hb).trans hsub⟩

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
