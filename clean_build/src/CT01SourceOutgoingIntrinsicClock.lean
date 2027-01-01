import CT01SourceCapCoreExact
import CT01CurrentOutgoingClosedMembership

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceOutgoingIntrinsicClock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceTruncatedCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedSuppliedClockRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "X" => ActualTwoCapAttachment x d G
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSurfaceCompactCoverPullback
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalProductCollar
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open SourceActualCapSphereCollar SourceActualCapInteriorCollar SourceActualCapSphereCoordinates SourceActualSeifertCap
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceCapCoreExact
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open scoped unitInterval
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingClosedMembership
open SourceActualCapNormalCharts SourceActualCapIntrinsicCollar SourceActualCapBoundaryTube SourceCompactChartFamily SourceIntervalClampHomotopy
open KnotHolonomy.Family.KnotTubeMap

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
def sameClockSourceIntrinsicClampHomotopy (c : ℝ) (hc : c < capCollarWidth x d) : C(ClampTime × O,O) :=
  ⟨fun p => ⟨currentIntrinsicCapClamp x d c hc p.1 p.2.val,
    actual_CT08_clamp_preserves_trim x d c hc p.1 p.2⟩,
    ((currentIntrinsicCapClamp_continuous x d c hc).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩


private def intrinsicFromPhysicalClock (θ : Circle) (s : T)
    (hs : s.val < capCollarWidth x d) : CapCollarSource x d :=
  (θ,⟨s.val,s.property.1.le,hs.le⟩)

/-- The same physical angle and time really are the corresponding native
intrinsic collar coordinates; the intrinsic clamp does not choose a second
curve or a different notion of height. -/
theorem actual_CT01_intrinsic_same_physical_collar (θ : Circle) (s : T)
    (hs : s.val < capCollarWidth x d) :
    capCollarParameter x d (intrinsicFromPhysicalClock x d θ s hs) =
      (physicalOutgoingOverlapParam x d G (θ,s)).val.val := by
  apply (sourceCap x d).map.isEmbedding.injective
  rw [capCollarParameter_value]
  have ho := congrArg Subtype.val (physicalOutgoingOverlapParam_point x d G (θ,s))
  change (sourceCap x d).map (physicalOutgoingOverlapParam x d G (θ,s)).val.val =
    (capAttachmentCapPoint x d (d.representative θ,s)).val at ho
  rw [ho]
  change (capSphereCollar x d) (tubeMap d.representative (θ,0),s.val) =
    (capSphereCollar x d) (d.representative θ,s.val)
  rw [tubeMap_zero]

private theorem capClockPos (p : outgoingParameterOpen x d)
    (hm : p.val ∈ capIntrinsicCollarRegion x d) :
    0 < (capIntrinsicCollarInverse x d p.val).2.val := by
  let q := capIntrinsicCollarInverse x d p.val
  have he := capIntrinsicCollarInverse_right x d p.val hm
  have ip : boundaryModel.IsInteriorPoint p.val := by
    have hx : (sourceCap x d).map p.val ∈ Metric.ball _ 1 := p.property
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact ((sourceCap x d).norm_lt_one_iff _).mp hx
  apply lt_of_le_of_ne q.2.property.1
  intro zz
  exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p.val).mp ip)
    (he ▸ (capCollarParameter_boundary_iff x d q).mpr zz.symm)

/-- An exact pointwise source for the outgoing component of the same-cut
strong deformation. The data are the actual intrinsic clamp, the original
cut t and its exact physical cap compact core. -/
theorem actual_CT01_outgoing_intrinsic_cut_posts
    (t : T) (ht : t.val < capCollarWidth x d) :
    let K := {p : outgoingParameterOpen x d | pushedOutgoingToFull x d G p ∈ ct01SourceCapsCompact x d G t}
    let H := sameClockSourceIntrinsicClampHomotopy x d t.val ht
    (∀ u p, p ∈ K → H (u,p) = p) ∧ (∀ p, H (1,p) ∈ K) := by
  intro K H
  have hfix (a : ClampTime) (p : outgoingParameterOpen x d) (hk : p ∈ K) : H (a,p) = p := by
    apply Subtype.ext
    change currentIntrinsicCapClamp x d t.val ht a p.val = p.val
    by_cases hreg : p.val ∈ capIntrinsicCollarRegion x d
    · let q := capIntrinsicCollarInverse x d p.val
      have hq : q.2.val < capCollarWidth x d := (capIntrinsicCollar x d).map_target hreg
      have hqeq := capIntrinsicCollarInverse_right x d p.val hreg
      have ge : t.val ≤ q.2.val := by
        by_contra neg
        have hlt : q.2.val < t.val := lt_of_not_ge neg
        let v : T := ⟨q.2.val,capClockPos x d p hreg,hlt.trans t.property.2⟩
        have sameq : intrinsicFromPhysicalClock x d q.1 v (hlt.trans ht) = q := Prod.ext rfl (Subtype.ext rfl)
        have ep : (physicalOutgoingOverlapParam x d G (q.1,v)).val = p := by
          apply Subtype.ext
          rw [← actual_CT01_intrinsic_same_physical_collar x d G q.1 v (hlt.trans ht),sameq]
          exact hqeq
        have hcore : ct01CurrentOutgoingPhysicalProduct x d G (q.1,v) ∈ ct01SourceCapsCompact x d G t := by
          change pushedOutgoingToFull x d G (physicalOutgoingOverlapParam x d G (q.1,v)).val ∈ _
          rwa [ep]
        exact (not_le_of_gt hlt) ((ct01_current_outgoing_product_closed_membership x d G t (q.1,v)).1.mp hcore)
      have e : currentIntrinsicCapClamp x d t.val ht a (capCollarParameter x d q) =
          capCollarParameter x d (coordinateClamp Circle (capCollarWidth x d) t.val ht.le a q) :=
        chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ a hq
      rw [coordinateClamp_fixed Circle _ _ ht.le a q ge,hqeq] at e
      exact e
    · classical
      change (if p.val ∈ (capIntrinsicCollar x d).target then _ else p.val) = p.val
      exact ite_eq_right hreg
  refine ⟨hfix,?_⟩
  intro p
  by_cases hk : p ∈ K
  · rw [hfix 1 p hk]
    exact hk
  obtain ⟨θ,u,hu,he⟩ :=
    actual_CT01_outgoing_source_outside_core_is_low_collar x d G t p hk
  have ep : (physicalOutgoingOverlapParam x d G (θ,u)).val = p :=
    (pushedOutgoingToFull_isOpenEmbedding x d G).injective he
  let q := intrinsicFromPhysicalClock x d θ u (hu.trans ht)
  have hq : q.2.val < capCollarWidth x d := hu.trans ht
  have hqeq : capCollarParameter x d q = p.val :=
    (actual_CT01_intrinsic_same_physical_collar x d G θ u (hu.trans ht)).trans (congrArg Subtype.val ep)
  have step : currentIntrinsicCapClamp x d t.val ht 1 (capCollarParameter x d q) =
      capCollarParameter x d (coordinateClamp Circle (capCollarWidth x d) t.val ht.le 1 q) :=
    chartMapFamily_source (capIntrinsicCollar x d).toOpenPartialHomeomorph _ 1 hq
  have eqEnd : coordinateClamp Circle (capCollarWidth x d) t.val ht.le 1 q =
      intrinsicFromPhysicalClock x d θ t ht := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change clampTime t.val 1 u.val = t.val
    change (1-(1:ℝ))*u.val+1*max u.val t.val = t.val
    simp [max_eq_right hu.le]
  rw [hqeq,eqEnd] at step
  have endAt : H (1,p) = (physicalOutgoingOverlapParam x d G (θ,t)).val := by
    apply Subtype.ext
    exact step.trans (actual_CT01_intrinsic_same_physical_collar x d G θ t ht)
  rw [endAt]
  exact (ct01_current_outgoing_product_closed_membership x d G t (θ,t)).1.mpr le_rfl

theorem actual_CT01_outgoing_source_coreSDR (t : T) (ht : t.val < capCollarWidth x d) :
    let K := {p : outgoingParameterOpen x d | pushedOutgoingToFull x d G p ∈ ct01SourceCapsCompact x d G t}
    ∃ (ret : C(outgoingParameterOpen x d,K))
      (H : C(unitInterval × outgoingParameterOpen x d,outgoingParameterOpen x d)),
      let i : C(K,outgoingParameterOpen x d) := ⟨Subtype.val,continuous_subtype_val⟩
      Function.LeftInverse ret i ∧ (∀ p,H (0,p)=p) ∧
      (∀ p,H (1,p)=i (ret p)) ∧ (∀ u p,H (u,i p)=i p) := by
  intro K
  let H := sameClockSourceIntrinsicClampHomotopy x d t.val ht
  obtain ⟨hfix,hpost⟩ := actual_CT01_outgoing_intrinsic_cut_posts x d G t ht
  let ret : C(outgoingParameterOpen x d,K) :=
    ⟨fun p => ⟨H (1,p),hpost p⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨ret,H,fun p => Subtype.ext (hfix 1 p.val p.property),?_,fun _ => rfl,?_⟩
  · intro p
    exact Subtype.ext (currentIntrinsicCapClamp_zero x d t.val ht p.val)
  · intro u p
    exact hfix u p.val p.property

#print axioms actual_CT01_outgoing_source_coreSDR
#print axioms actual_CT01_intrinsic_same_physical_collar
#print axioms actual_CT01_outgoing_intrinsic_cut_posts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceOutgoingIntrinsicClock
