import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeArcReplacement
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Outgoing actual cap face of the seam carrier. This does not yet supply
an original-side attachment lift or the incoming side. Both coordinates are
retained literally, rather than replacing the cap by an abstract cover. -/
def ActualCapNativeFace (n : ℕ) (p : CapSurface x) :=
  {z : CapFilledCarrier x d n × CapFullChartDomain x d p |
    z.1=capFullChartMap x d n p z.2}

def actualCapNativeFaceEquiv (n : ℕ) (p : CapSurface x) :
    CapFullChartDomain x d p ≃ ActualCapNativeFace x d n p where
  toFun q := ⟨(capFullChartMap x d n p q,q),rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl

theorem actualCapNativeFace_projection (n : ℕ) (p : CapSurface x)
    (z : ActualCapNativeFace x d n p) :
    capBranchedProjection x d n z.val.1=
      capLocalNativeTube x d p (capFullLocalProductCover x d n p z.val.2) := by
  rw [z.property]
  exact capBranchedProjection_chart x d n p z.val.2

theorem actualCapNativeFace_punctured_iff (n : ℕ) (p : CapSurface x)
    (z : ActualCapNativeFace x d n p) :
    z.val.1∉range (capBranchInclusion x d n) ↔ z.val.2.2.val≠0 := by
  rw [z.property]
  by_cases h : z.val.2.2.val=0
  · simp only [capFullChartMap,dif_pos h]
    constructor
    · intro hn
      exact False.elim (hn ⟨z.val.2.1.val,rfl⟩)
    · intro hn
      exact False.elim (hn h)
  · simp only [capFullChartMap,dif_neg h]
    constructor
    · intro _; exact h
    · intro _ hz
      obtain ⟨q,hq⟩ := hz
      exact capCoverInclusion_ne_branch x d n _ q hq.symm

/-- Actual punctured cap lift, including its retained native q_n projection.
No choice of seam lift or desired projection equation is an input. -/
theorem actualCapNativeFace_puncture_readback (n : ℕ) (p : CapSurface x)
    (q : capContractibleChart x d p × {v : E2 | v≠0 ∧ ‖v‖<capLocalNativeRadius x d}) :
    (actualCapNativeFaceEquiv x d n p (capLocalNativePunctureInclude x d p q)).val.1=
      capCoverInclusion x d n (SourceCapLocalNativeLift.capLocalNativeLift x d n p q) :=
  capFullChartMap_puncture x d n p q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapNativeFace_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapNativeFace_punctured_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapNativeFace_puncture_readback
