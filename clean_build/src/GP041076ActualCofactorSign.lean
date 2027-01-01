import GP041076CrossDefinition
noncomputable section
set_option autoImplicit false
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076

theorem original_e01_cofactor (u : KnotHolonomy.Dots.SharedGeometry.E4) :
    cofactorCross (EuclideanSpace.single 0 (1:ℝ)) (EuclideanSpace.single 1 (1:ℝ)) u =
      WithLp.toLp 2 ![0,0,-u 3,u 2] := by
  ext i
  fin_cases i <;> norm_num [cofactorCross,minor3,PiLp.single_apply]

theorem actual_unknot_second_normal :
    secondNormal unknotRepresentative 1 =
      WithLp.toLp 2 ![0,0,-(unitNormal unknotRepresentative 1) 3,(unitNormal unknotRepresentative 1) 2] := by
  rw [secondNormal,unknot_position_one,unknot_unitTangent_one]
  exact original_e01_cofactor _
#print axioms original_e01_cofactor
#print axioms actual_unknot_second_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076
