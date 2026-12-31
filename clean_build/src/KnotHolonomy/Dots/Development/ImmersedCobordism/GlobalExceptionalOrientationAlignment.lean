import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalOrientationCoefficients

/-! # Alignment of the actual negative exceptional frame with the constructed global orientation

The actual south frame chart is exactly a selected canonical local chart of the
global atlas, whose constructed orientation coefficient is +1.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem complexFour_first_unit : complexFour (1, 0) = (EuclideanSpace.single 0 1 : E4) := by
  ext i
  fin_cases i <;> simp [complexFour_coordinates]

theorem exceptionalSouth_selected_complex_chart :
    chartAt (ℂ × ℂ) (exceptionalPoint (southSphere 0)) = southBlowupChart := by
  change (if blowupHeight (southSphere 0) ≠ -1 then northBlowupChart else southBlowupChart) = _
  norm_num [southSphere]

theorem exceptionalSouth_selected_euclidean_chart :
    localBlowupEuclideanChart (exceptionalPoint (southSphere 0)) = exceptionalEuclideanChart true := by
  unfold localBlowupEuclideanChart
  rw [exceptionalSouth_selected_complex_chart]
  rfl

theorem exceptionalSouth_selected_shift :
    selectedLocalChartShift (exceptionalPoint (southSphere 0)) = complexFour (1, 0) := by
  unfold selectedLocalChartShift interiorChartShift
  rw [exceptionalSouth_selected_euclidean_chart, exceptionalEuclideanChart_zero_section]
  change EuclideanSpace.single 0 1 - complexFour (southSlope (southSphere 0), 0) = _
  rw [southSlope_southSphere]
  simp only [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, map_zero, sub_zero]
  exact complexFour_first_unit.symm

theorem exceptionalSouth_selected_halfspace_chart :
    localBlowupHalfspaceChart (exceptionalPoint (southSphere 0)) =
      exceptionalHalfspaceNormalChart true (southSphere 0) := by
  change (localBlowupEuclideanChart (exceptionalPoint (southSphere 0))).trans
      (positiveHalfspaceChart (selectedLocalChartShift (exceptionalPoint (southSphere 0)))) =
    (exceptionalEuclideanChart true).trans
      (positiveHalfspaceChart (complexFour (exceptionalParameterShift true (southSphere 0), 0)))
  rw [exceptionalSouth_selected_euclidean_chart, exceptionalSouth_selected_shift, exceptionalParameterShift_south_zero]

/-- Literal equality of actual global chart objects, not just an orientation-sign assertion. -/
theorem globalExceptionalSouthChart_eq_selected (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalExceptionalSouthChart d y = globalLocalChart d y (globalExceptionalLocal d y (southSphere 0)) := by
  change ((exceptionalHalfspaceNormalChart true (southSphere 0)).subtypeRestr
      (show Nonempty (globalLocalOpen d y) from ⟨globalExceptionalLocal d y (southSphere 0)⟩)).lift_openEmbedding
        (globalLocalSiteInclusion_isOpenEmbedding d y) =
    ((localBlowupHalfspaceChart (exceptionalPoint (southSphere 0))).subtypeRestr
      (show Nonempty (globalLocalOpen d y) from ⟨globalExceptionalLocal d y (southSphere 0)⟩)).lift_openEmbedding
        (globalLocalSiteInclusion_isOpenEmbedding d y)
  rw [exceptionalSouth_selected_halfspace_chart]

/-- The canonical chart used in the negative-normal calculation is positively oriented in the actual coherent global atlas. -/
theorem globalExceptionalSouthChart_positive_orientation (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ a : GlobalBlowupPieces d, globalPieceChart d a = globalExceptionalSouthChart d y ∧
      ∀ v : E4, globalOrientationCoefficient d a v = 1 := by
  refine ⟨.inr ⟨y, globalExceptionalLocal d y (southSphere 0)⟩, ?_, fun _ => rfl⟩
  exact (globalExceptionalSouthChart_eq_selected d y).symm

/-- The actual negative transverse frame now uses a proved positive chart of the constructed global orientation. -/
theorem globalExceptional_negative_frame_oriented (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    (∃ a : GlobalBlowupPieces d, globalPieceChart d a = globalExceptionalSouthChart d y ∧
      ∀ v : E4, globalOrientationCoefficient d a v = 1) ∧
      globalExceptionalIntersectionFrame d y ε hε < 0 :=
  ⟨globalExceptionalSouthChart_positive_orientation d y, globalExceptionalIntersectionFrame_negative d y ε hε hε0⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
