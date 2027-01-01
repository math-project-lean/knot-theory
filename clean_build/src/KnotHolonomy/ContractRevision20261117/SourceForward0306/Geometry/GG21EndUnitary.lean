import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndPhysical
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndUnitary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeEndFrameRegularity
open PositiveWeightSupply
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def closedEndParameter (p : UnitS3 × Completion.PositiveTime) : UnitS3 × Completion.EndTime :=
  (p.1,⟨p.2.val,by
    change 0 ≤ p.2.val
    have hp : 0 < p.2.val := p.2.property
    exact hp.le⟩)

theorem closedEndParameter_map (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    (if side then Completion.outerEnd d (closedEndParameter p)
      else Completion.innerEndMap d (closedEndParameter p)) = ASDGeometry.openEndMap side p := by
  cases side <;> rfl

theorem originalEnd_closed_parameter (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    (if side then Completion.outerEnd d (closedEndParameter (endParameter G side anchor q))
      else Completion.innerEndMap d (closedEndParameter (endParameter G side anchor q))) = q.val := by
  rw [closedEndParameter_map]
  exact congrArg Subtype.val (endPoint_endParameter G side anchor q hq)

variable (E : FramedSU2Bundle.{u} d G)
/-- The actual original complex-linear end frame, not a newly chosen fibre. -/
def originalEndFrameLinear (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : E.Fiber q ≃L[ℂ] SU2Model := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hb := endOpen_mem_endTrivialization E side q hq
  cases side with
  | false =>
    exact E.inner.continuousLinearEquivAt ℂ q.val hb
  | true =>
    exact E.outer.continuousLinearEquivAt ℂ q.val hb

/-- Original unitary framing fields apply at the SAME actual open-end point
through its explicit nonnegative end-time parameter. No metric is replaced. -/
theorem originalEndFrame_inverse_inner (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) (v w : SU2Model) :
    ⟪(originalEndFrameLinear E side q hq).symm v,
      (originalEndFrameLinear E side q hq).symm w⟫_ℂ = ⟪v,w⟫_ℂ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hp := originalEnd_closed_parameter side anchor q hq
  cases side with
  | false =>
    have h := E.inner_unitary (closedEndParameter (endParameter G false anchor q)) v w
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    rw [hp] at h
    have hb := endOpen_mem_endTrivialization E false q hq
    have hb' : q.val ∈ E.inner.baseSet := hb
    rw [E.inner.symmL_apply hb' v, E.inner.symmL_apply hb' w] at h
    change ⟪E.inner.symm q.val v, E.inner.symm q.val w⟫_ℂ = ⟪v,w⟫_ℂ
    exact h
  | true =>
    have h := E.outer_unitary (closedEndParameter (endParameter G true anchor q)) v w
    simp only [↓reduceIte] at hp
    rw [hp] at h
    have hb := endOpen_mem_endTrivialization E true q hq
    have hb' : q.val ∈ E.outer.baseSet := hb
    rw [E.outer.symmL_apply hb' v, E.outer.symmL_apply hb' w] at h
    change ⟪E.outer.symm q.val v, E.outer.symm q.val w⟫_ℂ = ⟪v,w⟫_ℂ
    exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndUnitary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndUnitary.originalEnd_closed_parameter
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndUnitary.originalEndFrame_inverse_inner
