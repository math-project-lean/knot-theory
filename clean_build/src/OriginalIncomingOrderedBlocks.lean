import OriginalIncomingNormalAxis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
/-- Tangential coordinates 0,1 then normal coordinates 2,3, with all signs positive. -/
def incomingOrderedBlocks : (E2 × E2) ≃ₗ[ℝ] E4 where
  toFun z := WithLp.toLp 2 ![z.1 0,z.1 1,z.2 0,z.2 1]
  invFun v := (WithLp.toLp 2 ![v 0,v 1],WithLp.toLp 2 ![v 2,v 3])
  left_inv z := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl

def incomingOrderedBlockEquiv : (E2 × E2) ≃L[ℝ] E4 := incomingOrderedBlocks.toContinuousLinearEquiv
def incomingOrderedBlockF : (E2 × E2) →L[ℝ] E4 := incomingOrderedBlockEquiv.toContinuousLinearMap

theorem incomingOrderedBlockF_coordinates (z : E2 × E2) :
    incomingOrderedBlockF z 0=z.1 0 ∧ incomingOrderedBlockF z 1=z.1 1 ∧
    incomingOrderedBlockF z 2=z.2 0 ∧ incomingOrderedBlockF z 3=z.2 1 := ⟨rfl,rfl,rfl,rfl⟩
theorem incomingOrderedBlockF_axis_iff (z : E2 × E2) :
    incomingNormalCoordinate (incomingOrderedBlockF z)=0 ↔ z.2=0 := by
  rw [incomingNormalCoordinate_zero_iff]
  change (z.2 0=0 ∧ z.2 1=0) ↔ z.2=0
  constructor
  · intro h; ext i; fin_cases i
    · exact h.1
    · exact h.2
  · intro h; rw [h]; exact ⟨rfl,rfl⟩

theorem incomingOrderedBlockF_shift (z : E2 × E2) (w : E2) :
    incomingOrderedBlockF z+incomingOrderedBlockF (0,w)=incomingOrderedBlockF (z.1,z.2+w) := by
  rw [←map_add]
  exact congrArg incomingOrderedBlockF (Prod.ext (add_zero z.1) rfl)

theorem incomingOrderedBlockF_shift_axis (z : E2 × E2) (w : E2) :
    incomingNormalCoordinate (incomingOrderedBlockF z+incomingOrderedBlockF (0,w))=0 ↔ z.2+w=0 := by
  rw [incomingOrderedBlockF_shift,incomingOrderedBlockF_axis_iff]

theorem incomingOrderedBlockF_ball_puncture (z : E2 × E2) (hz : incomingOrderedBlockF z∈Metric.ball (0:E4) 1) :
    (⟨incomingOrderedBlockF z,hz⟩ : incomingCapBall)∉incomingCapDivisor ↔ z.2≠0 := by
  exact not_congr ((originalIncomingBall_axis_iff _).trans (incomingOrderedBlockF_axis_iff z))
#print axioms incomingOrderedBlocks
#print axioms incomingOrderedBlockEquiv
#print axioms incomingOrderedBlockF_shift_axis
#print axioms incomingOrderedBlockF_ball_puncture
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
