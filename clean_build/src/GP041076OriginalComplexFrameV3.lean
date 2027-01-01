import GP041076ActualCofactorSign
noncomputable section
set_option autoImplicit false
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076

theorem incomingNormalEmbedding_one :
    incomingNormalEmbedding (1 : ℂ) = unitNormal unknotRepresentative 1 := by
  change normalDirections unknotRepresentative 1 (Complex.orthonormalBasisOneI.repr (1:ℂ)) = _
  rw [normalDirections_apply]
  change (1:ℝ) • unitNormal unknotRepresentative 1 + (0:ℝ) • secondNormal unknotRepresentative 1 = _
  rw [one_smul,zero_smul,add_zero]

theorem incomingNormalEmbedding_I :
    incomingNormalEmbedding Complex.I = secondNormal unknotRepresentative 1 := by
  change normalDirections unknotRepresentative 1 (Complex.orthonormalBasisOneI.repr Complex.I) = _
  rw [normalDirections_apply]
  change (0:ℝ) • unitNormal unknotRepresentative 1 + (1:ℝ) • secondNormal unknotRepresentative 1 = _
  rw [zero_smul,one_smul,zero_add]
#print KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01.physicalCalibratedVolume
#print axioms incomingNormalEmbedding_one
#print axioms incomingNormalEmbedding_I
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076
