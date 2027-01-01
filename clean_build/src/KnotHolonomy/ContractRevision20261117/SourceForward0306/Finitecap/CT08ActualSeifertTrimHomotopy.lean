import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PushFullSeifertFillIntoTrim
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar SourceActualCapNormalCharts
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open DG08 DG08.CurrentCompactChartFamily DG08.CurrentIntervalClampHomotopy
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "F" => CapSurface x
local notation "O" => outgoingParameterOpen x d

/-- The same actual collar deformation does not leave the trimmed cap
if it starts there: every interior positive clock stays positive. -/
theorem actual_CT08_clamp_preserves_trim
    (c : ℝ) (hc : c < capCollarWidth x d) (s : ClampTime) (p : O) :
    currentIntrinsicCapClamp x d c hc s p.val ∈ O := by
  apply (actual_outgoing_trim_iff_intrinsic_interior x d _).mpr
  by_contra h
  have H : boundaryModel.IsBoundaryPoint (currentIntrinsicCapClamp x d c hc s p.val) :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mpr h
  have ip : boundaryModel.IsInteriorPoint p.val :=
    (actual_outgoing_trim_iff_intrinsic_interior x d p.val).mp p.property
  by_cases hi : p.val ∈ capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p.val
    have hq : q.2.val < capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
    have e : capCollarParameter x d q = p.val := capIntrinsicCollarInverse_right x d p.val hi
    have ep : 0 < q.2.val := by
      apply lt_of_le_of_ne q.2.property.1
      intro zero
      exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p.val).mp ip)
        (e ▸ (capCollarParameter_boundary_iff x d q).mpr zero.symm)
    have hs : currentIntrinsicCapClamp x d c hc s (capCollarParameter x d q) =
        capCollarParameter x d (coordinateClamp Circle (capCollarWidth x d) c hc.le s q) :=
      chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ s hq
    rw [←e,hs] at H
    have z := (capCollarParameter_boundary_iff x d _).mp H
    have inz : q.2.val ≤ (coordinateClamp Circle (capCollarWidth x d) c hc.le s q).2.val :=
      clampTime_ge c s q.2.val
    linarith
  · have e : currentIntrinsicCapClamp x d c hc s p.val = p.val := by
      classical
      change (if p.val∈(capIntrinsicCollar x d).target then _ else p.val)=p.val
      exact ite_eq_right hi
    rw [e] at H
    exact (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p.val).mp ip H

/-- Same-map homotopy through the literal outgoing trimmed cap. -/
def actual_CT08_trim_clamp_homotopy (c : ℝ) (hc : c < capCollarWidth x d) : C(ClampTime × O,O) :=
  ⟨fun p => ⟨currentIntrinsicCapClamp x d c hc p.1 p.2.val,
    actual_CT08_clamp_preserves_trim x d c hc p.1 p.2⟩,
    ((currentIntrinsicCapClamp_continuous x d c hc).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- Literal trim inclusion is a homotopy equivalence for the SAME full
original Seifert cap; the two homotopies are the actual original clamp. -/
def actual_CT08_trim_inclusion_homotopy_equiv (c : ℝ) (cpos : 0 < c)
    (hc : c < capCollarWidth x d) : ContinuousMap.HomotopyEquiv O F := by
  let i : C(O,F) := ⟨Subtype.val,continuous_subtype_val⟩
  have hm (p : F) : currentIntrinsicCapClamp x d c hc 1 p ∈ O := by
    have H := currentIntrinsicCapClamp_one_mem x d c hc cpos p
    change ‖(sourceCap x d).map (currentIntrinsicCapClamp x d c hc 1 p)‖ < 1 at H
    change (sourceCap x d).map (currentIntrinsicCapClamp x d c hc 1 p) ∈ Metric.ball _ 1
    rw [Metric.mem_ball,dist_zero_right]
    exact H
  let j : C(F,O) := ⟨fun p => ⟨_,hm p⟩,
    ((currentIntrinsicCapClamp_continuous x d c hc).comp
      (continuous_const.prodMk continuous_id)).subtype_mk hm⟩
  have inner : ContinuousMap.Homotopy (ContinuousMap.id O) (j.comp i) := by
    refine ⟨actual_CT08_trim_clamp_homotopy x d c hc,?_,?_⟩
    · intro p
      exact Subtype.ext (currentIntrinsicCapClamp_zero x d c hc p.val)
    · intro p
      rfl
  let J : C(ClampTime × F,F) := ⟨fun p => currentIntrinsicCapClamp x d c hc p.1 p.2,
    currentIntrinsicCapClamp_continuous x d c hc⟩
  have outer : ContinuousMap.Homotopy (ContinuousMap.id F) (i.comp j) := by
    refine ⟨J,?_,?_⟩
    · intro p
      exact currentIntrinsicCapClamp_zero x d c hc p
    · intro p
      rfl
  exact { toFun := i, invFun := j, left_inv := ⟨inner.symm⟩, right_inv := ⟨outer.symm⟩ }

#print axioms actual_CT08_clamp_preserves_trim
#print axioms actual_CT08_trim_clamp_homotopy
#print axioms actual_CT08_trim_inclusion_homotopy_equiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
