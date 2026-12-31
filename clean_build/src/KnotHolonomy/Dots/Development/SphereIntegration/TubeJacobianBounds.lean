import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeMeasure
import KnotHolonomy.Family.KnotExterior

/-! Genuine uniform positive upper and lower bounds for the actual round
Cartesian tube-volume density on a smaller compact tube. These are round
measure comparisons, not a conical metric or grading-domain identification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior

/-- The actual native Cartesian Jacobian at the zero section is the true
positive angular knot speed, with no arclength normalization. -/
theorem tubeCartesianJacobian_zero (K : Representative) (s : Circle) :
    tubeCartesianJacobian K (s, 0) = tubeLongitudinalSpeed K s := by
  unfold tubeCartesianJacobian
  rw [tubeOrientedVectors_det, tubeAngularTangent_zero, angularTangent_eq_norm_smul_unitTangent,
    real_inner_smul_right, unitTangent_inner_self]
  simp [scale, denominator, tubeLongitudinalSpeed]

/-- One positive lower bound for the actual speed exists on the entire source circle. -/
theorem tubeLongitudinalSpeed_uniform_lower (K : Representative) :
    ∃ m : ℝ, 0 < m ∧ ∀ s : Circle, m ≤ tubeLongitudinalSpeed K s := by
  obtain ⟨m, hm, h⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).exists_forall_le'
    (tubeLongitudinalSpeed_continuous K).continuousOn
    (fun s _ => tubeLongitudinalSpeed_pos K s)
  exact ⟨m, hm, fun s => h s (mem_univ s)⟩

/-- Actual Jacobian comparability is derived uniformly, not supplied as a
coordinate-density certificate. The radius is strictly within the actual tube. -/
theorem exists_uniform_tubeJacobian_bounds (K : Representative) :
    ∃ r m M : ℝ, 0 < r ∧ r < tubeRadius K ∧ 0 < m ∧ 0 < M ∧
      IsCompact (closedRadialDomain r) ∧
      ∀ x ∈ closedRadialDomain r, m ≤ tubeCartesianJacobian K x ∧ tubeCartesianJacobian K x ≤ M := by
  obtain ⟨m₀, hm₀, hspeed⟩ := tubeLongitudinalSpeed_uniform_lower K
  let G : Set Source := {x | m₀ / 2 < tubeCartesianJacobian K x}
  have hg : IsOpen G := isOpen_lt continuous_const (tubeCartesianJacobian_continuous K)
  have hz : zeroSection ⊆ G := by
    rintro x ⟨s, rfl⟩
    change m₀ / 2 < tubeCartesianJacobian K (s, 0)
    rw [tubeCartesianJacobian_zero]
    exact (half_lt_self hm₀).trans_le (hspeed s)
  obtain ⟨δ, hδ, hG⟩ := zeroSection_isCompact.exists_thickening_subset_open hg hz
  let r := min δ (tubeRadius K) / 2
  have hr : 0 < r := half_pos (lt_min hδ (tubeRadius_pos K))
  have hrd : r < δ := (half_lt_self (lt_min hδ (tubeRadius_pos K))).trans_le (min_le_left _ _)
  have hrt : r < tubeRadius K :=
    (half_lt_self (lt_min hδ (tubeRadius_pos K))).trans_le (min_le_right _ _)
  have hne : (closedRadialDomain r).Nonempty := by
    refine ⟨(1, (0 : E2)), ?_⟩
    change ‖(0 : E2)‖ ≤ r
    simpa only [norm_zero] using hr.le
  obtain ⟨x₀, hx₀, hmax⟩ := (closedRadialDomain_isCompact r).exists_isMaxOn hne
    (tubeCartesianJacobian_continuous K).continuousOn
  refine ⟨r, m₀ / 2, tubeCartesianJacobian K x₀ + 1, hr, hrt, half_pos hm₀,
    by have hnonneg := tubeCartesianJacobian_nonneg K x₀; linarith, closedRadialDomain_isCompact r, ?_⟩
  intro x hx
  constructor
  · exact (hG (mem_zeroSection_thickening x δ (lt_of_le_of_lt hx hrd))).le
  · exact (hmax hx).trans (le_add_of_nonneg_right zero_le_one)

end KnotHolonomy.Dots.Development.SphereIntegration
