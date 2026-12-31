import KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming
import KnotHolonomy.Family.DoubleTwistSeifertDiskComplementCoordinates
import KnotHolonomy.Family.DoubleTwistDiagram
import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleIntervalMotion

/-!
# Same-source boundary height track and actual oriented-chart endpoint motion

A single time-independent displacement descends through the actual source
circle. No parameterized descent or desired isotopy certificate is assumed.
Far return connectors, surface framing and a completed surface are separate.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option maxHeartbeats 200000

namespace KnotHolonomy.Family.DoubleTwistSeifertBoundaryHeightTrack
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistProjectionRegular DoubleTwistDiagram
open DoubleTwistSeifertPermutation DoubleTwistSeifertLensRadialCoordinates DoubleTwistSeifertLensFilling
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertCarrierEndTrimming
open KnotHolonomy.Geometry OrientedCrossingSmoothing KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

/-- The existing genuinely selected high level; not a geometry input certificate. -/
def highLevel (m : ℕ) (hm : 0<m) : ℝ :=
  DoubleTwistSeifertDiskComplementCoordinates.highHeight m hm attachingSides

theorem highLevel_pos (m : ℕ) (hm : 0<m) : 0<highLevel m hm := by
  have h := (DoubleTwistSeifertDiskComplementCoordinates.highHeight_bounds m hm attachingSides).1
  change 3<highLevel m hm at h
  linarith

/-- Both actual zero cuts lie strictly inside the true phase support interval. -/
theorem heightZeroCut_bounds (m : ℕ) (hm : 0<m) :
    0<leftZeroCut m hm ∧ rightZeroCut m hm<2*(m:ℝ) := by
  have hl := cosineChart_source_range m (zeroHalf m hm)
    (actualInverse_mem_source m (zeroHalf m hm) (footprintGap m hm/2))
  have hr := cosineChart_source_range m (lastHalf m hm)
    (actualInverse_mem_source m (lastHalf m hm) (footprintGap m hm/2))
  change firstGapClock m hm∈Ioo (firstClock m hm-1/4) (firstClock m hm+1/4) at hl
  change lastGapClock m hm∈Ioo (lastClock m hm-1/4) (lastClock m hm+1/4) at hr
  rw [firstClock_eq] at hl
  rw [lastClock_eq] at hr
  constructor
  · linarith [hl.1,(leftZeroCut_bounds m hm).1]
  · linarith [hr.2,(rightZeroCut_bounds m hm).2]

/-- One scalar displacement, independent of time. -/
def boxHeightDelta (m : ℕ) (hm : 0<m) (b : Fin 4) (s : ℝ) : ℝ :=
  carrierHeight m hm (highLevel m hm) s+
    strandSign (boxLabel b)*(splitBeta m hm s-1)*Real.sin (fullPhase m s)

theorem boxHeightDelta_smooth (m : ℕ) (hm : 0<m) (b : Fin 4) :
    ContDiff ℝ ∞ (boxHeightDelta m hm b) :=
  (carrierHeight_smooth m hm _).add
    ((contDiff_const.mul ((splitBeta_smooth m hm).sub contDiff_const)).mul (actualPhase_smooth m).sin)

theorem boxHeightDelta_zero_collar (m : ℕ) (hm : 0<m) (b : Fin 4) (s : ℝ)
    (hs : s≤0 ∨ 2*(m:ℝ)≤s) : boxHeightDelta m hm b s=0 := by
  have hsin : Real.sin (fullPhase m s)=0 := by
    simpa [correction,strand,straight,strandSign] using congrFun (correction_zero_collar m 0 s hs) 2
  have hh : carrierHeight m hm (highLevel m hm) s=0 := by
    rcases hs with hs | hs
    · exact carrierHeight_zero_left m hm _ s (hs.trans (heightZeroCut_bounds m hm).1.le)
    · exact carrierHeight_zero_right m hm _ s ((heightZeroCut_bounds m hm).2.le.trans hs)
  simp [boxHeightDelta,hh,hsin]

/-- The literal height-axis inclusion, distinct from the escape's first-coordinate normal. -/
def heightLinear : ℝ→L[ℝ]Space :=
  ContinuousLinearMap.pi (![0,0,ContinuousLinearMap.id ℝ ℝ])

@[simp] theorem heightLinear_apply (x : ℝ) : heightLinear x=![0,0,x] := by
  ext i
  fin_cases i <;> simp [heightLinear]

/-- Literal actual height-only displacement on the unchanged four source clocks. -/
def rawDisplacement (m : ℕ) (hm : 0<m) (t : ℝ) : Space :=
  ∑ b : Fin 4, heightLinear
    (boxHeightDelta m hm b (boxParameter m b t))

theorem rawDisplacement_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (rawDisplacement m hm) := by
  apply ContDiff.sum
  intro b _
  exact heightLinear.contDiff.comp
    ((boxHeightDelta_smooth m hm b).comp (boxParameter_smooth m b))

theorem rawDisplacement_left (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t≤1) :
    rawDisplacement m hm t=0 := by
  have hz (b : Fin 4) : boxHeightDelta m hm b (boxParameter m b t)=0 := by
    apply boxHeightDelta_zero_collar
    apply boxParameter_before
    linarith [boxStart_nonneg m b]
  simp [rawDisplacement,hz]

theorem rawDisplacement_right (m : ℕ) (hm : 0<m) (t : ℝ) (ht : period m-1≤t) :
    rawDisplacement m hm t=0 := by
  have hz (b : Fin 4) : boxHeightDelta m hm b (boxParameter m b t)=0 := by
    apply boxHeightDelta_zero_collar
    apply boxParameter_after
    linarith [boxEnd_before_period m b]
  simp [rawDisplacement,hz]

theorem rawDisplacement_seam (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t∈Ioo (-radius) radius) :
    rawDisplacement m hm (t+period m)=rawDisplacement m hm t := by
  rw [rawDisplacement_right m hm _ (by dsimp [radius] at ht; linarith [ht.1]),
    rawDisplacement_left m hm t (by dsimp [radius] at ht; linarith [ht.2])]

def periodicDisplacement (m : ℕ) (hm : 0<m) : ℝ→Space :=
  PeriodicCircleCurve.periodize (period_pos m) (rawDisplacement m hm)

theorem periodicDisplacement_periodic (m : ℕ) (hm : 0<m) :
    Function.Periodic (periodicDisplacement m hm) (period m) :=
  PeriodicCircleCurve.periodize_periodic (period_pos m) _

theorem periodicDisplacement_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (periodicDisplacement m hm) :=
  PeriodicCircleCurve.periodize_contDiff (period_pos m) (rawDisplacement_smooth m hm)
    radius_pos (rawDisplacement_seam m hm)

theorem periodicDisplacement_eq_raw (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t∈Ico 0 (period m)) :
    periodicDisplacement m hm t=rawDisplacement m hm t :=
  PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) _ ht

/-- One genuine smooth descended displacement on the actual source Circle. -/
def dCircle (m : ℕ) (hm : 0<m) : Circle→Space :=
  PeriodicCircleCurve.descend (period_pos m) (periodicDisplacement_periodic m hm)

theorem dCircle_smooth (m : ℕ) (hm : 0<m) : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (dCircle m hm) :=
  PeriodicCircleCurve.descend_contMDiff (period_pos m) (periodicDisplacement_periodic m hm)
    (periodicDisplacement_smooth m hm)

theorem dCircle_scaled_exp (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t∈Ico 0 (period m)) :
    dCircle m hm (Circle.exp (2*Real.pi/period m*t))=rawDisplacement m hm t := by
  rw [dCircle,PeriodicCircleCurve.descend_scaled_exp,periodicDisplacement_eq_raw m hm t ht]

def rawBoundaryTrack (m : ℕ) (hm : 0<m) (tau t : ℝ) : Space :=
  rawCurve m t+Real.smoothTransition tau • rawDisplacement m hm t

/-- Fixed joint construction: no per-time descent, no pointwise smoothness shortcut. -/
def boundaryTrack (m : ℕ) (hm : 0<m) (p : ℝ×Circle) : Space :=
  circleCurve m p.2+Real.smoothTransition p.1 • dCircle m hm p.2

theorem boundaryTrack_joint_smooth (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (boundaryTrack m hm) := by
  exact ((circleCurve_smooth m).comp contMDiff_snd).add
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul
      ((dCircle_smooth m hm).comp contMDiff_snd))

theorem boundaryTrack_slice_smooth (m : ℕ) (hm : 0<m) (tau : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (fun z => boundaryTrack m hm (tau,z)) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun _ : Circle => Real.smoothTransition tau) := contMDiff_const
  exact (circleCurve_smooth m).add (hs.smul (dCircle_smooth m hm))

@[simp] theorem boundaryTrack_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    boundaryTrack m hm (0,z)=circleCurve m z := by simp [boundaryTrack]

@[simp] theorem boundaryTrack_one (m : ℕ) (hm : 0<m) (z : Circle) :
    boundaryTrack m hm (1,z)=circleCurve m z+dCircle m hm z := by simp [boundaryTrack]

theorem boundaryTrack_scaled_exp (m : ℕ) (hm : 0<m) (tau t : ℝ) (ht : t∈Ico 0 (period m)) :
    boundaryTrack m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawBoundaryTrack m hm tau t := by
  rw [boundaryTrack,circleCurve_scaled_exp m t ht,dCircle_scaled_exp m hm t ht]
  rfl

@[simp] theorem rawDisplacement_zero (m : ℕ) (hm : 0<m) (t : ℝ) :
    rawDisplacement m hm t 0=0 := by simp [rawDisplacement,Finset.sum_apply]

@[simp] theorem rawDisplacement_one (m : ℕ) (hm : 0<m) (t : ℝ) :
    rawDisplacement m hm t 1=0 := by simp [rawDisplacement,Finset.sum_apply]

@[simp] theorem dCircle_zero (m : ℕ) (hm : 0<m) (z : Circle) : dCircle m hm z 0=0 := by
  obtain ⟨t,ht,rfl⟩ := scaled_exp_surjective_Ico m z
  rw [dCircle_scaled_exp m hm t ht,rawDisplacement_zero]

@[simp] theorem dCircle_one (m : ℕ) (hm : 0<m) (z : Circle) : dCircle m hm z 1=0 := by
  obtain ⟨t,ht,rfl⟩ := scaled_exp_surjective_Ico m z
  rw [dCircle_scaled_exp m hm t ht,rawDisplacement_one]

theorem boundaryTrack_projection (m : ℕ) (hm : 0<m) (tau : ℝ) :
    (fun z : Circle => PlanarLift.projection (boundaryTrack m hm (tau,z)))=(actualDiagram m).curve := by
  funext z
  rw [actualDiagram_curve]
  change PlanarLift.projection (boundaryTrack m hm (tau,z))=PlanarLift.projection (circleCurve m z)
  ext i
  fin_cases i <;> simp [boundaryTrack,PlanarLift.projection]

/-- The same actual phase collars exclude every other traversal's displacement. -/
private theorem other_box_parameter_collar (m : ℕ) (b c : Fin 4) (hcb : c≠b) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    boxParameter m c t≤0 ∨ 2*(m:ℝ)≤boxParameter m c t := by
  rcases lt_or_gt_of_ne hcb with hc | hc
  · apply boxParameter_after
    linarith [boxStart_gap m c b hc,ht.1]
  · apply boxParameter_before
    linarith [boxStart_gap m b c hc,ht.2]

theorem rawDisplacement_box_source (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    rawDisplacement m hm t=heightLinear (boxHeightDelta m hm b (boxParameter m b t)) := by
  classical
  unfold rawDisplacement
  apply Finset.sum_eq_single b
  · intro c _ hcb
    rw [boxHeightDelta_zero_collar m hm c _ (other_box_parameter_collar m b c hcb t ht),map_zero]
  · intro hb
    simp at hb

theorem boxHeightDelta_root (m : ℕ) (hm : 0<m) (b : Fin 4) (k : Fin (2*m)) :
    boxHeightDelta m hm b (rootParameter m k)=carrierHeight m hm (highLevel m hm) (rootParameter m k) := by
  simp [boxHeightDelta,splitBeta_root]

/-- BOTH crossing branches receive the same literal scalar displacement. -/
theorem dCircle_sourcePoint (m : ℕ) (hm : 0<m) (q : CrossingIndex m) (i : Fin 2) :
    dCircle m hm (DoubleTwistCrossingIndex.sourcePoint m q i)=
      heightLinear (carrierHeight m hm (highLevel m hm) (rootParameter m q.2)) := by
  rw [DoubleTwistCrossingIndex.sourcePoint,dCircle_scaled_exp m hm _ (sourceClock_mem_Ico m q i),
    rawDisplacement_box_source m hm _ _ (sourceClock_mem_box m q i)]
  rw [sourceClock,traversalClock_parameter,boxHeightDelta_root]

def height (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) : ℝ :=
  boundaryTrack m hm (tau,z) 2

theorem height_smooth (m : ℕ) (hm : 0<m) (tau : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (height m hm tau) :=
  (contMDiff_pi_space.mp (boundaryTrack_slice_smooth m hm tau)) 2

@[simp] theorem height_sourcePoint (m : ℕ) (hm : 0<m) (tau : ℝ) (q : CrossingIndex m) (i : Fin 2) :
    height m hm tau (DoubleTwistCrossingIndex.sourcePoint m q i)=
      actualHeight m (DoubleTwistCrossingIndex.sourcePoint m q i)+
        Real.smoothTransition tau*carrierHeight m hm (highLevel m hm) (rootParameter m q.2) := by
  rw [height,boundaryTrack,dCircle_sourcePoint]
  simp only [heightLinear_apply,Pi.add_apply,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul]
  rfl

/-- Exact old crossing-height DIFFERENCE, for every one of the actual 4*m pairs. -/
theorem height_crossing_difference (m : ℕ) (hm : 0<m) (tau : ℝ) (q : CrossingIndex m) :
    height m hm tau (DoubleTwistCrossingIndex.sourcePoint m q 0)-
      height m hm tau (DoubleTwistCrossingIndex.sourcePoint m q 1)=
    actualHeight m (DoubleTwistCrossingIndex.sourcePoint m q 0)-
      actualHeight m (DoubleTwistCrossingIndex.sourcePoint m q 1) := by
  rw [height_sourcePoint,height_sourcePoint]
  ring

/-- Complete actual diagram-fiber exhaustion, not merely the listed pairs. -/
theorem height_difference_double (m : ℕ) (hm : 0<m) (tau : ℝ) (x y : Circle)
    (hne : x≠y) (hxy : (actualDiagram m).curve x=(actualDiagram m).curve y) :
    height m hm tau x-height m hm tau y=actualHeight m x-actualHeight m y := by
  obtain ⟨q,hq|hq⟩ := (actualDiagram_double_iff m x y).mp ⟨hne,hxy⟩
  · rcases hq with ⟨rfl,rfl⟩
    exact height_crossing_difference m hm tau q
  · rcases hq with ⟨rfl,rfl⟩
    have h := height_crossing_difference m hm tau q
    linarith

theorem boundaryTrack_compatibleHeight (m : ℕ) (hm : 0<m) (tau : ℝ) :
    CompatibleHeight (actualDiagram m) (height m hm tau) := by
  refine ⟨height_smooth m hm tau,?_⟩
  intro c
  have h := height_difference_double m hm tau c.val.1 c.val.2 c.property.1 c.property.2
  have ho := (actualDiagram_compatibleHeight m).order c
  change actualHeight m c.val.1>actualHeight m c.val.2 ↔ (actualDiagram m).over c=true at ho
  have hi : height m hm tau c.val.1>height m hm tau c.val.2 ↔
      actualHeight m c.val.1>actualHeight m c.val.2 := by
    constructor <;> intro hlt <;> linarith
  exact hi.trans ho

theorem boundaryTrack_lift_eq (m : ℕ) (hm : 0<m) (tau : ℝ) :
    PlanarLift.lift (actualDiagram m).curve (height m hm tau)=
      (fun z : Circle => boundaryTrack m hm (tau,z)) := by
  funext z
  have hp := congrFun (boundaryTrack_projection m hm tau) z
  ext i
  fin_cases i
  · change (actualDiagram m).curve z 0=boundaryTrack m hm (tau,z) 0
    exact (congrFun hp 0).symm
  · change (actualDiagram m).curve z 1=boundaryTrack m hm (tau,z) 1
    exact (congrFun hp 1).symm
  · rfl

/-- Existing actual regular-plane and compatible-height normal forms give native embedding. -/
theorem boundaryTrack_slice_isSmoothEmbedding (m : ℕ) (hm : 0<m) (tau : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle => boundaryTrack m hm (tau,z)) := by
  have h := (boundaryTrack_compatibleHeight m hm tau).lift_isSmoothEmbedding
  rw [boundaryTrack_lift_eq] at h
  exact h

theorem boundaryTrack_isDiffImmersionAt (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Space) (fun w : Circle => boundaryTrack m hm (tau,w)) z :=
  (boundaryTrack_slice_isSmoothEmbedding m hm tau).isImmersion.isDiffImmersionAt (by simp) z

theorem boundaryTrack_mfderiv_injective (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ,Space) (fun w : Circle => boundaryTrack m hm (tau,w)) z) :=
  (boundaryTrack_slice_isSmoothEmbedding m hm tau).isImmersion.mfderiv_injective (by simp) z

def sliceEmbedding (m : ℕ) (hm : 0<m) (tau : ℝ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ,Space) Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z => boundaryTrack m hm (tau,z))
    (boundaryTrack_slice_isSmoothEmbedding m hm tau)

@[simp] theorem sliceEmbedding_apply (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    sliceEmbedding m hm tau z=boundaryTrack m hm (tau,z) := rfl

theorem sliceEmbedding_zero (m : ℕ) (hm : 0<m) : sliceEmbedding m hm 0=spaceEmbedding m := by
  ext z i
  exact congrFun (boundaryTrack_zero m hm z) i

def finalSpaceEmbedding (m : ℕ) (hm : 0<m) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ,Space) Space :=
  sliceEmbedding m hm 1

@[simp] theorem finalSpaceEmbedding_apply (m : ℕ) (hm : 0<m) (z : Circle) :
    finalSpaceEmbedding m hm z=boundaryTrack m hm (1,z) := rfl

/-- Correct the actual spatial movie by the SAME fixed linear coordinates at both endpoints. -/
def correctedTrack (m : ℕ) (hm : 0<m) (p : ℝ×Circle) : Space :=
  OrientedSphereChart.coordinateChange (boundaryTrack m hm p)

theorem correctedTrack_joint_smooth (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (correctedTrack m hm) :=
  OrientedSphereChart.coordinateChange.toDiffeomorph.contMDiff.comp (boundaryTrack_joint_smooth m hm)

theorem correctedTrack_slice_isSmoothEmbedding (m : ℕ) (hm : 0<m) (tau : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle => correctedTrack m hm (tau,z)) := by
  have h := boundaryTrack_slice_isSmoothEmbedding m hm tau
  exact ⟨h.isImmersion.comp_diffeomorph OrientedSphereChart.coordinateChange.toDiffeomorph,
    OrientedSphereChart.coordinateChange.toDiffeomorph.toHomeomorph.isEmbedding.comp h.isEmbedding⟩

def finalV2Representative (m : ℕ) (hm : 0<m) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (finalSpaceEmbedding m hm)

@[simp] theorem finalV2Representative_apply (m : ℕ) (hm : 0<m) (z : Circle) :
    finalV2Representative m hm z=OrientedSphereChart.embedding (boundaryTrack m hm (1,z)) := rfl

/-- Actual sphere endpoint motion. No same-time track property of the backend is claimed. -/
theorem exists_boundaryHeight_v2_motion (m : ℕ) (hm : 0<m) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀z, Ψ.final (OrientedDoubleTwistEmbedding.actualRepresentative m z)=finalV2Representative m hm z := by
  obtain ⟨Ψ,hΨ⟩ := CircleIntervalMotion.exists_sphere_interval_motion_of_ordered (correctedTrack m hm)
    (correctedTrack_joint_smooth m hm) (a:=0) (b:=1) (by norm_num)
    (fun t _ => correctedTrack_slice_isSmoothEmbedding m hm t)
  refine ⟨Ψ,?_⟩
  intro z
  have h0 : SphereChart.embedding (correctedTrack m hm (0,z))=
      OrientedDoubleTwistEmbedding.actualRepresentative m z := by
    rw [correctedTrack,boundaryTrack_zero,OrientedDoubleTwistEmbedding.actualRepresentative_frozen_coordinates]
  have h1 : SphereChart.embedding (correctedTrack m hm (1,z))=finalV2Representative m hm z :=
    (OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding_frozen_coordinates (finalSpaceEmbedding m hm) z).symm
  have hz := hΨ z
  rw [h0,h1] at hz
  exact hz

theorem finalV2_ambientEquiv (m : ℕ) (hm : 0<m) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) (finalV2Representative m hm) := by
  obtain ⟨Ψ,hΨ⟩ := exists_boundaryHeight_v2_motion m hm
  exact KnotType.AmbientEquiv.of_diffeotopy Ψ hΨ

theorem finalV2_knot_eq (m : ℕ) (hm : 0<m) :
    KnotType.mk (finalV2Representative m hm)=OrientedDoubleTwistEmbedding.actualKnot m :=
  ((KnotType.mk_eq_mk_iff _ _).mpr (finalV2_ambientEquiv m hm)).symm

/-- Actual four source-clock phase interiors. No abstract outer-boundary certificate. -/
def activeSourceClocks (m : ℕ) : Set ℝ :=
  ⋃ b : Fin 4, Ioo (boxStart m b+1) (boxStart m b+width m-1)

theorem rawDisplacement_off_activeSourceClocks (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∉activeSourceClocks m) : rawDisplacement m hm t=0 := by
  have hz (b : Fin 4) : boxHeightDelta m hm b (boxParameter m b t)=0 := by
    apply boxHeightDelta_zero_collar
    by_cases hl : t≤boxStart m b+1
    · exact boxParameter_before m b t hl
    · apply boxParameter_after
      by_contra hr
      exact ht (mem_iUnion.mpr ⟨b,⟨lt_of_not_ge hl,lt_of_not_ge hr⟩⟩)
  simp [rawDisplacement,hz]

theorem boundaryTrack_off_activeSourceClocks (m : ℕ) (hm : 0<m) (tau t : ℝ)
    (ht : t∈Ico 0 (period m)) (ho : t∉activeSourceClocks m) :
    boundaryTrack m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawCurve m t := by
  rw [boundaryTrack_scaled_exp m hm tau t ht,rawBoundaryTrack,
    rawDisplacement_off_activeSourceClocks m hm t ho,smul_zero,add_zero]

/-- Literal expression on each of the SAME four labelled source traversals. -/
theorem rawBoundaryTrack_box_source (m : ℕ) (hm : 0<m) (tau : ℝ) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    rawBoundaryTrack m hm tau t=
      boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
        (fun s => Real.smoothTransition tau*carrierHeight m hm (highLevel m hm) s)
        (fun s => 1+Real.smoothTransition tau*(splitBeta m hm s-1))
        (ribbonEdge (boxLabel b) (boxParameter m b t)) := by
  rw [rawBoundaryTrack,rawCurve_box_source m b t ht,rawDisplacement_box_source m hm b t ht,heightLinear_apply]
  let s := boxParameter m b t
  let k := strandSign (boxLabel b)
  ext j
  fin_cases j
  · change (boxTranslation m b 0+s)+Real.smoothTransition tau*(0:ℝ)=boxTranslation m b 0+s
    ring
  · change (boxTranslation m b 1+k*Real.cos (fullPhase m s))+Real.smoothTransition tau*(0:ℝ)=
      boxTranslation m b 1+k*Real.cos (fullPhase m s)
    ring
  · change (boxTranslation m b 2+k*Real.sin (fullPhase m s))+
      Real.smoothTransition tau*boxHeightDelta m hm b s=
      boxTranslation m b 2+(Real.smoothTransition tau*carrierHeight m hm (highLevel m hm) s+
        k*((1+Real.smoothTransition tau*(splitBeta m hm s-1))*Real.sin (fullPhase m s)))
    dsimp [boxHeightDelta,k]
    ring

theorem boundaryTrack_box_source (m : ℕ) (hm : 0<m) (tau : ℝ) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    boundaryTrack m hm (tau,Circle.exp (2*Real.pi/period m*t))=
      boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
        (fun s => Real.smoothTransition tau*carrierHeight m hm (highLevel m hm) s)
        (fun s => 1+Real.smoothTransition tau*(splitBeta m hm s-1))
        (ribbonEdge (boxLabel b) (boxParameter m b t)) :=
  (boundaryTrack_scaled_exp m hm tau t (box_source_mem_Ico m b t ht)).trans
    (rawBoundaryTrack_box_source m hm tau b t ht)

theorem boundaryTrack_one_box_source (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    boundaryTrack m hm (1,Circle.exp (2*Real.pi/period m*t))=
      boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
        (carrierHeight m hm (highLevel m hm)) (splitBeta m hm)
        (ribbonEdge (boxLabel b) (boxParameter m b t)) := by
  rw [boundaryTrack_box_source m hm 1 b t ht]
  have hH : (fun s : ℝ => Real.smoothTransition 1*carrierHeight m hm (highLevel m hm) s)=
      carrierHeight m hm (highLevel m hm) := by funext s; simp
  have hβ : (fun s : ℝ => 1+Real.smoothTransition 1*(splitBeta m hm s-1))=splitBeta m hm := by
    funext s
    simp
  rw [hH,hβ]

/-- Literal high-core edges in both physical boxes, with actual source labels and clocks. -/
theorem boundaryTrack_highcore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    boundaryTrack m hm (1,Circle.exp (2*Real.pi/period m*
      traversalClock m (physicalBoxTraversal p i) s))=
      constantRibbon m hm p (highLevel m hm) (ribbonEdge i s) := by
  have hb : s∈Icc (-1) (width m-1) := by
    rw [firstClock_eq,lastClock_eq] at hs
    dsimp [width]
    constructor <;> linarith [hs.1,hs.2]
  rw [boundaryTrack_one_box_source m hm _ _ (traversalClock_mem_box m _ s hb),
    physicalBoxTraversal_translation,physicalBoxTraversal_label,traversalClock_parameter]
  ext j
  fin_cases j
  · rfl
  · rfl
  · change physicalTranslation m p 2+(carrierHeight m hm (highLevel m hm) s+
      strandSign i*SplitTwistRibbon.splitCoefficient (fullPhase m) (splitBeta m hm) s)=
      physicalTranslation m p 2+(highLevel m hm+
        strandSign i*SplitTwistRibbon.splitCoefficient (fullPhase m) (splitBeta m hm) s)
    rw [carrierHeight_eq_H m hm (highLevel m hm) s hs]

theorem finalV2Representative_highcore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    finalV2Representative m hm (Circle.exp (2*Real.pi/period m*
      traversalClock m (physicalBoxTraversal p i) s))=
      OrientedSphereChart.embedding (constantRibbon m hm p (highLevel m hm) (ribbonEdge i s)) := by
  rw [finalV2Representative_apply,boundaryTrack_highcore m hm p i s hs]

end KnotHolonomy.Family.DoubleTwistSeifertBoundaryHeightTrack
