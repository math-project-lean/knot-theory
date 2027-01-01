import MP05981ActualSphereConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitSheets SourceActualCapCyclicCover SourceActualCapRadialMembrane
open SourceCapRadialFilledExtension SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (e : CapSlitCoverFiber x d n)
/-- Same actual initial point and projection, not a relabeling of sheets. -/
theorem actualRadialLift_eq_current (q : CapRadialOpenParameters x) :
    capRadialLiftSheet x d n e q = DG08.currentRadialSheetLift x d n e q := by
  let scale : C(I,Set.Ico (0:ℝ) 1) :=
    ⟨fun t => ⟨t.val*q.2.val,mul_nonneg t.property.1 q.2.property.1,
      (mul_le_of_le_one_left q.2.property.1 t.property.2).trans_lt q.2.property.2⟩,
      ((continuous_subtype_val).mul continuous_const).subtype_mk _⟩
  let f : I → CapCyclicComplementCover x d n :=
    fun t => capRadialLiftSheet x d n e (q.1,scale t)
  let g : I → CapCyclicComplementCover x d n :=
    fun t => DG08.currentRadialSheetLift x d n e (q.1,scale t)
  have hf : Continuous f := (capRadialLiftSheet x d n e).continuous.comp
    (continuous_const.prodMk scale.continuous)
  have hg : Continuous g := (DG08.currentRadialSheetLift x d n e).continuous.comp
    (continuous_const.prodMk scale.continuous)
  have hp : capCyclicCoverProjection x d n ∘ f = capCyclicCoverProjection x d n ∘ g := by
    funext t
    change capCyclicCoverProjection x d n (capRadialLiftSheet x d n e (q.1,scale t)) =
      capCyclicCoverProjection x d n (DG08.currentRadialSheetLift x d n e (q.1,scale t))
    rw [capRadialLiftSheet_projection,DG08.currentRadialSheetLift_projection]
    rfl
  have sz : scale 0 = ⟨0,by norm_num⟩ := Subtype.ext (zero_mul _)
  have so : scale 1 = q.2 := Subtype.ext (one_mul _)
  have h0 : f 0 = g 0 := by
    change capRadialLiftSheet x d n e (q.1,scale 0) =
      DG08.currentRadialSheetLift x d n e (q.1,scale 0)
    rw [sz,capRadialLiftSheet_zero,DG08.currentRadialSheetLift_zero]
  have he := congrFun ((capCyclicCoverProjection_isCovering x d n).eq_of_comp_eq hf hg hp 0 h0) 1
  change capRadialLiftSheet x d n e (q.1,scale 1) =
    DG08.currentRadialSheetLift x d n e (q.1,scale 1) at he
  simpa only [so] using he

theorem actualRadialFilled_eq_current (q : CapSurface x × I) :
    capRadialFilled x d n e q = DG08.currentRadialFilled x d n e q := by
  by_cases h : q.2.val < 1
  · rw [capRadialFilled_interior x d n e q h,DG08.currentRadialFilled_interior x d n e q h,
      actualRadialLift_eq_current]
  · have ht : q.2 = 1 := Subtype.ext (le_antisymm q.2.property.2 (le_of_not_gt h))
    rcases q with ⟨p,t⟩
    dsimp only at ht
    subst t
    rw [capRadialFilled_axis,DG08.currentRadialFilled_axis]
#print axioms actualRadialLift_eq_current
#print axioms actualRadialFilled_eq_current
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
