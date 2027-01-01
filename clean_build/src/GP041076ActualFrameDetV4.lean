import GP041076ActualCofactorSign
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076

theorem e01_cofactor_det (u : KnotHolonomy.Dots.SharedGeometry.E4) :
    Matrix.det (fun i j : Fin 4 =>
      (![EuclideanSpace.single 0 (1:ℝ),EuclideanSpace.single 1 (1:ℝ),u,
        cofactorCross (EuclideanSpace.single 0 (1:ℝ)) (EuclideanSpace.single 1 (1:ℝ)) u] j) i) =
      (u 2)^2+(u 3)^2 := by
  rw [original_e01_cofactor]
  change Matrix.det (!![1,0,u 0,0; 0,1,u 1,0; 0,0,u 2,-u 3; 0,0,u 3,u 2] : Matrix (Fin 4) (Fin 4) ℝ) = _
  rw [Matrix.det_succ_row_zero]
  norm_num [Matrix.det_fin_three,Matrix.det_fin_two,Fin.sum_univ_succ,PiLp.single_apply]
  ring

theorem actual_unknot_normal_coefficient_pos :
    0 < ((unitNormal unknotRepresentative 1) 2)^2+((unitNormal unknotRepresentative 1) 3)^2 := by
  have hn : (unitNormal unknotRepresentative 1) 2 ≠ 0 ∨
      (unitNormal unknotRepresentative 1) 3 ≠ 0 := by
    by_contra! h
    have he : secondNormal unknotRepresentative 1 = 0 := by
      rw [actual_unknot_second_normal]
      ext i
      fin_cases i <;> simp [h.1,h.2]
    have hh := secondNormal_norm unknotRepresentative 1
    rw [he,norm_zero] at hh
    norm_num at hh
  rcases hn with h | h
  · have hp := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg ((unitNormal unknotRepresentative 1) 3)]
  · have hp := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg ((unitNormal unknotRepresentative 1) 2)]

theorem actual_unknot_ordered_frame_det_pos :
    0 < Matrix.det (fun i j : Fin 4 => (fourFrame unknotRepresentative 1 j) i) := by
  rw [fourFrame,secondNormal,unknot_position_one,unknot_unitTangent_one,e01_cofactor_det]
  exact actual_unknot_normal_coefficient_pos
#print axioms e01_cofactor_det
#print axioms actual_unknot_normal_coefficient_pos
#print axioms actual_unknot_ordered_frame_det_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076
