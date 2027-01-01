import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentFilledRadialSheet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (e : CurrentRadialOriginFiber x d n)

private def throughOrigin (q : CapRadialOpenParameters x) : C(I,CapRadialOpenParameters x) where
  toFun t := (q.1,⟨t.val*q.2.val, mul_nonneg t.property.1 q.2.property.1,
    (mul_le_of_le_one_left q.2.property.1 t.property.2).trans_lt q.2.property.2⟩)
  continuous_toFun := continuous_const.prodMk
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)

private theorem throughOrigin_zero (q : CapRadialOpenParameters x) :
    throughOrigin x q 0 = (q.1,⟨0,by norm_num⟩) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    exact zero_mul _

private theorem throughOrigin_one (q : CapRadialOpenParameters x) :
    throughOrigin x q 1 = q := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    exact one_mul _

/-- A radial sheet is literally determined by the original slit projection
and the exact point of its origin fibre. This compares constructions in
one qualified covering, not two differently compiled carriers. -/
theorem currentRadialSheetLift_unique
    (L : C(CapRadialOpenParameters x,CapCyclicComplementCover x d n))
    (proj : ∀ q, capCyclicCoverProjection x d n (L q) =
      sourceCapSlitInclusion x d (capRadialInteriorMap x d q))
    (zero : ∀ p, L (p,⟨0,by norm_num⟩)=e.val) :
    L = currentRadialSheetLift x d n e := by
  apply ContinuousMap.ext
  intro q
  let γ := ((sourceCapSlitInclusion x d).comp (capRadialInteriorMap x d)).comp (throughOrigin x q)
  have γ₀ : γ 0 = capCyclicCoverProjection x d n e.val := by
    change sourceCapSlitInclusion x d (capRadialInteriorMap x d (throughOrigin x q 0)) = _
    rw [←proj,throughOrigin_zero,zero]
  let cov := capCyclicCoverProjection_isCovering x d n
  have hL : (fun t => L (throughOrigin x q t)) = cov.liftPath γ e.val γ₀ :=
    (cov.eq_liftPath_iff γ₀).mpr
      ⟨L.continuous.comp (throughOrigin x q).continuous,funext (fun t => proj _),
        (congrArg L (throughOrigin_zero x q)).trans (zero q.1)⟩
  have hR : (fun t => currentRadialSheetLift x d n e (throughOrigin x q t)) =
      cov.liftPath γ e.val γ₀ :=
    (cov.eq_liftPath_iff γ₀).mpr
      ⟨(currentRadialSheetLift x d n e).continuous.comp (throughOrigin x q).continuous,
        funext (fun t => currentRadialSheetLift_projection x d n e _),
        (congrArg (currentRadialSheetLift x d n e) (throughOrigin_zero x q)).trans
          (currentRadialSheetLift_zero x d n e q.1)⟩
  have h := congrFun (hL.trans hR.symm) (1:I)
  change L (throughOrigin x q 1) = currentRadialSheetLift x d n e (throughOrigin x q 1) at h
  rwa [throughOrigin_one] at h

#print axioms currentRadialSheetLift_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
