import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndUnitary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeEndFrameRegularity
open PositiveWeightSupply GG21EndUnitary GG21EndAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- SAME original physical end frame, now with its proved original metric
isometry. The auxiliary anchor is the actual point itself. -/
def originalEndFrame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : E.Fiber q ≃ₗᵢ[ℂ] SU2Model where
  toLinearEquiv := (originalEndFrameLinear E side q hq).toLinearEquiv
  norm_map' := by
    intro v
    let F := originalEndFrameLinear E side q hq
    have h := originalEndFrame_inverse_inner E side ⟨q,hq⟩ q hq (F v) (F v)
    change ⟪F.symm (F v), F.symm (F v)⟫_ℂ = ⟪F v,F v⟫_ℂ at h
    rw [F.symm_apply_apply] at h
    have hn : ‖v‖^2=‖F v‖^2 :=
      (norm_sq_eq_re_inner (𝕜:=ℂ) v).trans
        ((congrArg Complex.re h).trans (norm_sq_eq_re_inner (𝕜:=ℂ) (F v)).symm)
    change ‖F v‖=‖v‖
    nlinarith [norm_nonneg (F v), norm_nonneg v]

theorem originalEndFrame_apply (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (v : E.Fiber q) :
    originalEndFrame E side q hq v = ASDReference.endCoefficient E side q v := by
  cases side <;> rfl

/-- The original column used in the physical connection dictionary is
literal conjugation by this constructed original unitary frame. -/
theorem originalEndAdjointValue_frame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) (v : SU2Model) :
    nativeEndAdjointValue E side q A v =
      originalEndFrame E side q hq (AdjointFiber.toEnd _ A
        ((originalEndFrame E side q hq).symm v)) := by
  have h := nativeEndAdjointValue_action E side q hq A
    ((originalEndFrame E side q hq).symm v)
  rw [← originalEndFrame_apply E side q hq, LinearIsometryEquiv.apply_symm_apply] at h
  rw [originalEndFrame_apply]
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndFrame.originalEndFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndFrame.originalEndAdjointValue_frame
