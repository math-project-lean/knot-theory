import CT01OriginalSeifertTrimPush
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar SourceActualCapNormalCharts SourceCompactChartFamily SourceIntervalClampHomotopy
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
open KnotHolonomy.Geometry.SurfaceLocalGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "F" => CapSurface x
local notation "O" => outgoingParameterOpen x d

private theorem trim_iff_intrinsic_interior (p : F) :
    p ∈ O ↔ boundaryModel.IsInteriorPoint p := by
  change (sourceCap x d).map p ∈ Metric.ball _ 1 ↔ _
  rw [Metric.mem_ball,dist_zero_right]
  exact (sourceCap x d).norm_lt_one_iff p

section
variable (c : ℝ) (hc : c < capCollarWidth x d)
private def currentCapCoordinateClamp (s : ClampTime) (q : CapCollarSource x d) :
    CapCollarSource x d := coordinateClamp Circle (capCollarWidth x d) c hc.le s q

/-- The historical formula with its threshold made explicit, acting on the
actual current intrinsic collar. The historical threshold has not been
identified with any independently chosen value. -/
def currentIntrinsicCapClamp (s : ClampTime) (p : CapSurface x) : CapSurface x :=
  chartMapFamily (capIntrinsicCollar x d).toOpenPartialHomeomorph
    (currentCapCoordinateClamp x d c hc) s p

theorem currentIntrinsicCapClamp_continuous :
    Continuous (fun q : ClampTime × CapSurface x => currentIntrinsicCapClamp x d c hc q.1 q.2) := by
  let K : Set (CapCollarSource x d) := {q | q.2.val ≤ c}
  apply chartMapFamily_continuous (capIntrinsicCollar x d).toOpenPartialHomeomorph
    (currentCapCoordinateClamp x d c hc) (coordinateClamp_continuous Circle _ _ hc.le) K
  · exact (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  · intro q hq
    exact lt_of_le_of_lt hq hc
  · intro s q hq
    exact coordinateClamp_fixed Circle _ _ _ s q (not_le.mp hq).le
  · intro s q hq
    exact clampInterval_lt hc s q.2 hq

theorem currentIntrinsicCapClamp_zero (p : CapSurface x) :
    currentIntrinsicCapClamp x d c hc 0 p = p :=
  chartMapFamily_identity (capIntrinsicCollar x d).toOpenPartialHomeomorph _ _
    (coordinateClamp_zero Circle _ _ _) p

theorem currentIntrinsicCapClamp_one_mem (hc0 : 0 < c) (p : CapSurface x) :
    currentIntrinsicCapClamp x d c hc 1 p ∈ outgoingParameterOpen x d := by
  change (sourceCap x d).map _ ∈ Metric.ball _ 1
  rw [Metric.mem_ball,dist_zero_right]
  apply ((sourceCap x d).norm_lt_one_iff _).mpr
  by_contra h
  have hb : boundaryModel.IsBoundaryPoint (currentIntrinsicCapClamp x d c hc 1 p) :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mpr h
  by_cases hi : p ∈ capIntrinsicCollarRegion x d
  · let q := capIntrinsicCollarInverse x d p
    have hq : q.2.val < capCollarWidth x d := (capIntrinsicCollar x d).map_target hi
    have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
    have hsrc : currentIntrinsicCapClamp x d c hc 1 (capCollarParameter x d q) =
        capCollarParameter x d (currentCapCoordinateClamp x d c hc 1 q) :=
      chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ 1 hq
    rw [←he,hsrc] at hb
    have hzero := (capCollarParameter_boundary_iff x d (currentCapCoordinateClamp x d c hc 1 q)).mp hb
    have hle := coordinateClamp_endpoint_ge Circle (capCollarWidth x d) c hc.le q
    have : (currentCapCoordinateClamp x d c hc 1 q).2.val=0 := hzero
    change c ≤ (currentCapCoordinateClamp x d c hc 1 q).2.val at hle
    linarith
  · have hfix : currentIntrinsicCapClamp x d c hc 1 p = p := by
      classical
      change (if p∈(capIntrinsicCollar x d).target then _ else p)=p
      exact ite_eq_right hi
    rw [hfix] at hb
    exact hi (capIntrinsicCollarRegion_contains_boundary x d p hb)

end

/-- The same actual collar deformation does not leave the trimmed cap
if it starts there: every interior positive clock stays positive. -/
theorem actual_CT08_clamp_preserves_trim
    (c : ℝ) (hc : c < capCollarWidth x d) (s : ClampTime) (p : O) :
    currentIntrinsicCapClamp x d c hc s p.val ∈ O := by
  apply (trim_iff_intrinsic_interior x d _).mpr
  by_contra h
  have H : boundaryModel.IsBoundaryPoint (currentIntrinsicCapClamp x d c hc s p.val) :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mpr h
  have ip : boundaryModel.IsInteriorPoint p.val :=
    (trim_iff_intrinsic_interior x d p.val).mp p.property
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
    exact currentIntrinsicCapClamp_one_mem x d c hc cpos p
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


def actualTrimHomotopyEquiv : ContinuousMap.HomotopyEquiv O F :=
  actual_CT08_trim_inclusion_homotopy_equiv x d (capCollarWidth x d / 2)
    (by linarith [capCollarWidth_pos x d]) (by linarith [capCollarWidth_pos x d])

#print axioms currentIntrinsicCapClamp_continuous
#print axioms actual_CT08_clamp_preserves_trim
#print axioms actualTrimHomotopyEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
