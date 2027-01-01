import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualRadialSlit
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CurrentRadialOriginFiber (n : ℕ) :=
  {e : CapCyclicComplementCover x d n //
    capCyclicCoverProjection x d n e = sourceCapSlitInclusion x d (sourceCapSlitOrigin x d)}

private def scaleRadialParameter :
    C(I × CapRadialOpenParameters x,CapRadialOpenParameters x) where
  toFun q := (q.2.1,⟨q.1.val*q.2.2.val,
    mul_nonneg q.1.property.1 q.2.2.property.1,
    (mul_le_of_le_one_left q.2.2.property.1 q.1.property.2).trans_lt q.2.2.property.2⟩)
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)

private def radialContraction : C(I × CapRadialOpenParameters x,SourceCapComplement x d) :=
  (sourceCapSlitInclusion x d).comp ((capRadialInteriorMap x d).comp (scaleRadialParameter x))

private theorem radialContraction_zero (n : ℕ) (e : CurrentRadialOriginFiber x d n)
    (q : CapRadialOpenParameters x) :
    radialContraction x d (0,q)=capCyclicCoverProjection x d n e.val := by
  rw [e.property]
  apply congrArg (sourceCapSlitInclusion x d)
  apply Subtype.ext
  change ((0 : ℝ)*q.2.val) • (sourceCap x d).map q.1 = _
  exact (by rw [zero_mul,zero_smul]; rfl)

private theorem radialContraction_one (q : CapRadialOpenParameters x) :
    radialContraction x d (1,q)=sourceCapSlitInclusion x d (capRadialInteriorMap x d q) := by
  apply congrArg (sourceCapSlitInclusion x d)
  apply Subtype.ext
  change ((1 : ℝ)*q.2.val) • (sourceCap x d).map q.1 = q.2.val • (sourceCap x d).map q.1
  rw [one_mul]

private def currentRadialHomotopyLift (n : ℕ) (e : CurrentRadialOriginFiber x d n) :
    C(I × CapRadialOpenParameters x,CapCyclicComplementCover x d n) :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy
    (radialContraction x d) (ContinuousMap.const _ e.val) (radialContraction_zero x d n e)

/-- The coherent actual lift of the radial slit on the chosen original
origin fibre, built with the current covering homotopy, not old sheet binaries. -/
def currentRadialSheetLift (n : ℕ) (e : CurrentRadialOriginFiber x d n) :
    C(CapRadialOpenParameters x,CapCyclicComplementCover x d n) :=
  (currentRadialHomotopyLift x d n e).comp
    ⟨fun q => ((1:I),q),continuous_const.prodMk continuous_id⟩

theorem currentRadialSheetLift_projection (n : ℕ) (e : CurrentRadialOriginFiber x d n)
    (q : CapRadialOpenParameters x) :
    capCyclicCoverProjection x d n (currentRadialSheetLift x d n e q)=
      sourceCapSlitInclusion x d (capRadialInteriorMap x d q) := by
  have h := congrFun ((capCyclicCoverProjection_isCovering x d n).liftHomotopy_lifts
    (radialContraction x d) (ContinuousMap.const _ e.val) (radialContraction_zero x d n e)) (1,q)
  exact h.trans (radialContraction_one x d q)

theorem currentRadialSheetLift_zero (n : ℕ) (e : CurrentRadialOriginFiber x d n)
    (p : CapSurface x) :
    currentRadialSheetLift x d n e (p,⟨0,by norm_num⟩)=e.val := by
  let q : CapRadialOpenParameters x := (p,⟨0,by norm_num⟩)
  let cov := capCyclicCoverProjection_isCovering x d n
  change (cov.liftHomotopy (radialContraction x d) (ContinuousMap.const _ e.val)
    (radialContraction_zero x d n e)) (1,q)=e.val
  rw [IsCoveringMap.liftHomotopy_apply]
  have hc : (radialContraction x d).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I q)) =
      ContinuousMap.const I (capCyclicCoverProjection x d n e.val) := by
    apply ContinuousMap.ext
    intro t
    change radialContraction x d (t,q)=capCyclicCoverProjection x d n e.val
    rw [e.property]
    apply congrArg (sourceCapSlitInclusion x d)
    apply Subtype.ext
    change (t.val*0) • (sourceCap x d).map p = _
    rw [mul_zero,zero_smul]
    rfl
  simp only [ContinuousMap.const_apply]
  have aux (P : C(I,SourceCapComplement x d))
      (hP : P 0 = capCyclicCoverProjection x d n e.val)
      (h : P = ContinuousMap.const I (capCyclicCoverProjection x d n e.val)) :
      cov.liftPath P e.val hP 1 = e.val := by
    subst P
    rw [IsCoveringMap.liftPath_const]
    rfl
  exact aux _ _ hc

#print axioms currentRadialSheetLift_projection
#print axioms currentRadialSheetLift_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
