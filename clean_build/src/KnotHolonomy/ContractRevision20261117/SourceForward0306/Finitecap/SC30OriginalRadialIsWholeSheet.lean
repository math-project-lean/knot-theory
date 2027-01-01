import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30WholeSlitLabelledSheets
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
private def alongOriginalRay (p : CapSurface x) (a : Ico (0:ℝ) 1) :
    C(unitInterval,CapRadialOpenParameters x) where
  toFun t := (p,⟨t.val*a.val,mul_nonneg t.property.1 a.property.1,
    (mul_le_of_le_one_left a.property.1 t.property.2).trans_lt a.property.2⟩)
  continuous_toFun := continuous_const.prodMk ((continuous_subtype_val.mul continuous_const).subtype_mk _)
/-- At every point strictly before the branch the actual sphere radial lift is
the global simply-connected sheet with precisely its physical origin label. -/
theorem originalRadial_is_exact_whole_sheet (e : CurrentRadialOriginFiber x d n)
    (p : CapSurface x) (a : Ico (0:ℝ) 1) :
    currentRadialSheetLift x d n e (p,a) =
      wholeSlitSheet x d n e (capRadialInteriorMap x d (p,a)) := by
  let ray := alongOriginalRay x p a
  let base := (sourceCapSlitInclusion x d).comp ((capRadialInteriorMap x d).comp ray)
  let f := (currentRadialSheetLift x d n e).comp ray
  let g := (wholeSlitSheet x d n e).comp ((capRadialInteriorMap x d).comp ray)
  have rz : ray 0 = (p,⟨0,by norm_num⟩) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext; change 0*a.val=0;rw [zero_mul]
  have ro : ray 1=(p,a) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext; change 1*a.val=a.val;rw [one_mul]
  have pf : capCyclicCoverProjection x d n ∘ f = base := funext fun t =>
    currentRadialSheetLift_projection x d n e (ray t)
  have pg : capCyclicCoverProjection x d n ∘ g = base := funext fun t =>
    congrFun (wholeSlitSheet_projects x d n e) _
  have f0 : f 0=e.val := by change currentRadialSheetLift x d n e (ray 0) = _;rw [rz,currentRadialSheetLift_zero]
  have g0 : g 0=e.val := by
    change wholeSlitSheet x d n e (capRadialInteriorMap x d (ray 0)) = _
    rw [rz,capRadialInteriorMap_zero,wholeSlitSheet_base]
  have h0 : base 0=capCyclicCoverProjection x d n e.val :=
    (congrFun pf 0).symm.trans (congrArg (capCyclicCoverProjection x d n) f0)
  have eq := (((capCyclicCoverProjection_isCovering x d n).eq_liftPath_iff' h0).mpr ⟨pf,f0⟩).trans
    (((capCyclicCoverProjection_isCovering x d n).eq_liftPath_iff' h0).mpr ⟨pg,g0⟩).symm
  have endEq := congrArg (fun F : C(unitInterval,CapCyclicComplementCover x d n) => F 1) eq
  change currentRadialSheetLift x d n e (ray 1) = wholeSlitSheet x d n e (capRadialInteriorMap x d (ray 1)) at endEq
  simpa only [ro] using endEq
#print axioms originalRadial_is_exact_whole_sheet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
