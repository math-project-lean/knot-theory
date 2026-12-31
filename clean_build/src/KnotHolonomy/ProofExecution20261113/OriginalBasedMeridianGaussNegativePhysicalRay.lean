import KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
import KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
import KnotHolonomy.Family.DoubleTwistComplementPushout

/-! The literal B4331 meridian: exactly one preimage of the negative physical
third axis in the original two positive clocks. The access and return arcs,
including the clock seams, are part of the map throughout. -/
noncomputable section
open Set
open scoped Topology unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open KnotHolonomy.Family.SmoothTwistBox (Space)
open KnotHolonomy.Family.DoubleTwistLayout
open KnotHolonomy.Family.DoubleTwistIntervals
open KnotHolonomy.Family.DoubleTwistPieceData
open KnotHolonomy.Family.DoubleTwistPieceEvaluations
open KnotHolonomy.Family.DoubleTwistCurve
open KnotHolonomy.Family.DoubleTwistEmbedding
open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistOverlapRetraction (planeBasePoint)
open KnotHolonomy.Family.DoubleTwistCutOrientation (cutSource)
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base planeSpatialMap_val positiveRepresentative)
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Family.DoubleTwistComplementPushout
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveLoop_apply)
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay

private def based (m : ℕ) : Path (coverBasePoint m) (coverBasePoint m) :=
  ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm

private theorem based_class (m : ℕ) :
    positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦based m⟧) =
      complementMeridian (positiveRepresentative m) := by
  rw [← positiveBoundaryGroupEquiv_cut_zero, spatialCutMeridian_eq_planar]
  congr 1
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk (based m) =
    ((Path.Homotopic.Quotient.mk (meridianLoop 0)).map (planeSpatialMap m)).cast
      (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl

private def negZ : Space := ![0, 0, -1]

private theorem negZ_ne_zero : negZ ≠ 0 := by
  intro h
  have hh := congrFun h (2 : Fin 3)
  norm_num [negZ] at hh

private theorem direction_ne_zero :
    versionCoordinates .positive negZ ≠ 0 := by
  intro h
  exact negZ_ne_zero ((versionCoordinates .positive).injective
    (h.trans (map_zero (versionCoordinates .positive)).symm))

private def rawDiff (m : ℕ) (p : Torus) : Space :=
  (closedLoopMap (based m) p.2).1 - circleCurve m (closedLoopMap positiveLoop p.1)

private theorem rawDiff_ne (m : ℕ) (p : Torus) : rawDiff m p ≠ 0 := by
  intro h
  exact (closedLoopMap (based m) p.2).property
    ⟨closedLoopMap positiveLoop p.1, (sub_eq_zero.mp h).symm⟩

private theorem gauss_at (m : ℕ) (p : Torus) :
    (orderedGauss m (based m) p : E3) =
      ‖versionCoordinates .positive (rawDiff m p)‖⁻¹ •
        versionCoordinates .positive (rawDiff m p) := rfl

private theorem projected_on_cut (m : ℕ) (t : unitInterval) :
    (based m t).1 = ![cutAxis m, (meridianLoop 0 t).1 0, (meridianLoop 0 t).1 1] :=
  planeSpatialMap_val m (meridianLoop 0 t)

private theorem whisker_nonneg (t : unitInterval) :
    0 ≤ (baseWhisker 0 t).1 1 := by
  unfold baseWhisker
  rw [Path.trans_apply]
  split_ifs
  · change (0 : ℝ) ≤ 1
    norm_num
  · change (0 : ℝ) ≤ 1 - (2 * (t : ℝ) - 1)
    linarith [t.property.2]

private def phaseTime (t : unitInterval) (ha : 1/2 ≤ (t : ℝ)) (hb : (t : ℝ) ≤ 3/4) :
    unitInterval :=
  ⟨4 * (t : ℝ) - 2, by constructor <;> linarith⟩

private theorem on_circle (t : unitInterval) (ha : 1/2 < (t : ℝ)) (hb : (t : ℝ) ≤ 3/4) :
    meridianLoop 0 t =
      circleAround 0 (positiveLoop (phaseTime t ha.le hb)) := by
  rw [meridianLoop, Path.trans_apply, dite_eq_right (not_le.mpr ha), Path.trans_apply]
  rw [dite_eq_left (show 2 * (t : ℝ) - 1 ≤ (1/2 : ℝ) by linarith)]
  change circleAround 0 (positiveLoop _) = circleAround 0 (positiveLoop _)
  congr 2
  apply Subtype.ext
  change 2 * (2 * (t : ℝ) - 1) = 4 * (t : ℝ) - 2
  ring

private theorem negative_in_circle (t : unitInterval) (hz : (meridianLoop 0 t).1 1 < 0) :
    (1/2 : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ 3/4 := by
  have ha : (1/2 : ℝ) < (t : ℝ) := by
    by_contra! hh
    rw [meridianLoop, Path.trans_apply, dite_eq_left hh] at hz
    exact (not_lt_of_ge (whisker_nonneg _)) hz
  refine ⟨ha, ?_⟩
  by_contra! hb
  rw [meridianLoop, Path.trans_apply, dite_eq_right (not_le.mpr ha), Path.trans_apply,
    dite_eq_right (show ¬ 2 * (t : ℝ) - 1 ≤ (1/2 : ℝ) by linarith), Path.symm_apply] at hz
  exact (not_lt_of_ge (whisker_nonneg _)) hz

private theorem quarter_phase (z : Circle) (j : Fin 4)
    (hy : (circleAround 0 z).1 0 = cutY j) (hz : (circleAround 0 z).1 1 < 0) :
    j = 0 ∧ (z : ℂ) = -Complex.I := by
  have hab : |(z : ℂ).re| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
  have hr := abs_le.mp hab
  change (1 : ℝ) + (1/4) * (z : ℂ).re = cutY j at hy
  change (1/4 : ℝ) * (z : ℂ).im < 0 at hz
  have hj : j = 0 := by
    fin_cases j <;> norm_num [cutY] at hy ⊢ <;> linarith only [hy, hr.1, hr.2]
  have h0 : (z : ℂ).re = 0 := by
    rw [hj] at hy
    norm_num [cutY] at hy
    linarith
  have hu := Circle.normSq_coe z
  have hi : (z : ℂ).im < 0 := by linarith
  have hs : (z : ℂ).im ^ 2 = 1 := by
    simp only [Complex.normSq_apply, h0, zero_mul, zero_add] at hu
    simpa only [pow_two] using hu
  have hI : (z : ℂ).im = -1 := by
    have hp : ((z : ℂ).im + 1) * ((z : ℂ).im - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hp).elim (fun h => by linarith) (fun h => by linarith)
  refine ⟨hj, ?_⟩
  apply Complex.ext <;> simp [h0, hI]

private theorem phase_threeQuarter :
    (Circle.exp (2 * Real.pi * (3/4 : ℝ)) : ℂ) = -Complex.I := by
  rw [show 2 * Real.pi * (3/4 : ℝ) = Real.pi + Real.pi / 2 by ring,
    Circle.exp_add, Circle.coe_mul]
  apply Complex.ext <;> simp [Circle.coe_exp]

private theorem phase_time_unique (q : unitInterval) (hq : (positiveLoop q : ℂ) = -Complex.I) :
    (q : ℝ) = 3/4 := by
  have hq1 : (q : ℝ) < 1 := by
    by_contra! h
    have hq' : q = 1 := Subtype.ext (le_antisymm q.property.2 h)
    rw [hq', Path.target, Circle.coe_one] at hq
    have hh := congrArg Complex.im hq
    norm_num at hh
  rw [positiveLoop_apply] at hq
  have he : Circle.exp (2 * Real.pi * (q : ℝ)) =
      Circle.exp (2 * Real.pi * (3/4 : ℝ)) :=
    Subtype.ext (hq.trans phase_threeQuarter.symm)
  have hp : 0 < 2 * Real.pi := by positivity
  have hi := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    (show 2 * Real.pi * (q : ℝ) ∈ Ico 0 (2 * Real.pi) from
      ⟨mul_nonneg hp.le q.property.1, by simpa using mul_lt_mul_of_pos_left hq1 hp⟩)
    (show 2 * Real.pi * (3/4 : ℝ) ∈ Ico 0 (2 * Real.pi) from
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩) he
  exact mul_left_cancel₀ hp.ne' hi

private def knotLift (m : ℕ) : unitInterval :=
  ⟨cutClock m 0 / period m,
    div_nonneg (cutClock_mem_Ico m 0).1 (period_pos m).le,
    (div_le_one (period_pos m)).2 (cutClock_mem_Ico m 0).2.le⟩

private def loopLift : unitInterval := ⟨11/16, by norm_num, by norm_num⟩

private def root (m : ℕ) : Torus :=
  (((knotLift m : ℝ) : LoopCircle), (((loopLift : ℝ)) : LoopCircle))

private theorem cut_on_lift (m : ℕ) :
    closedLoopMap positiveLoop (root m).1 = cutSource m 0 := by
  change closedLoopMap positiveLoop (((knotLift m : ℝ)) : LoopCircle) = _
  rw [closedLoopMap_apply, positiveLoop_apply, cutSource]
  congr 1
  change 2 * Real.pi * (cutClock m 0 / period m) = _
  ring

private theorem cut_curve (m : ℕ) : circleCurve m (cutSource m 0) = cutPoint m 0 := by
  rw [cutSource, circleCurve_scaled_exp m _ (cutClock_mem_Ico m 0), rawCurve_cutClock]

private theorem knot_quotient_unique (m : ℕ) (s : LoopCircle)
    (hs : closedLoopMap positiveLoop s = cutSource m 0) : s = (root m).1 := by
  obtain ⟨u, hu⟩ := unitInterval_coe_surjective s
  change ((u : ℝ) : LoopCircle) = s at hu
  have h0 : (knotLift m : ℝ) < 1 :=
    (div_lt_one (period_pos m)).2 (cutClock_mem_Ico m 0).2
  have qaux (q : unitInterval) (hql : (q : ℝ) < 1)
      (hq : closedLoopMap positiveLoop ((q : ℝ) : LoopCircle) = cutSource m 0) :
      q = knotLift m := by
    have he := hq.trans (cut_on_lift m).symm
    change closedLoopMap positiveLoop ((q : ℝ) : LoopCircle) =
      closedLoopMap positiveLoop ((knotLift m : ℝ) : LoopCircle) at he
    rw [closedLoopMap_apply, closedLoopMap_apply, positiveLoop_apply, positiveLoop_apply] at he
    have hp : 0 < 2 * Real.pi := by positivity
    have hi := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      (show 2 * Real.pi * (q : ℝ) ∈ Ico 0 (2 * Real.pi) from
        ⟨mul_nonneg hp.le q.property.1, by simpa using mul_lt_mul_of_pos_left hql hp⟩)
      (show 2 * Real.pi * (knotLift m : ℝ) ∈ Ico 0 (2 * Real.pi) from
        ⟨mul_nonneg hp.le (knotLift m).property.1, by simpa using mul_lt_mul_of_pos_left h0 hp⟩) he
    exact Subtype.ext (mul_left_cancel₀ hp.ne' hi)
  by_cases h : (u : ℝ) < 1
  · have huEq := qaux u h ((congrArg (closedLoopMap positiveLoop) hu).trans hs)
    exact hu.symm.trans (congrArg (fun x : unitInterval => ((x : ℝ) : LoopCircle)) huEq)
  · have hu1 : (u : ℝ) = 1 := le_antisymm u.property.2 (not_lt.mp h)
    have hquot : ((u : ℝ) : LoopCircle) = 0 := by
      rw [hu1, AddCircle.coe_period]
    have hz : ((0 : ℝ) : LoopCircle) = s := by
      simpa only [AddCircle.coe_zero] using hquot.symm.trans hu
    have he := qaux (0 : unitInterval) (by norm_num) (by change closedLoopMap positiveLoop ((0 : ℝ) : LoopCircle) = _; rwa [hz])
    rw [← hz]
    exact congrArg (fun x : unitInterval => ((x : ℝ) : LoopCircle)) he

private theorem rawDiff_root (m : ℕ) : rawDiff m (root m) = (1/4 : ℝ) • negZ := by
  let q := phaseTime loopLift (by norm_num [loopLift]) (by norm_num [loopLift])
  have hq : (q : ℝ) = 3/4 := by norm_num [q, phaseTime, loopLift]
  have hp : (positiveLoop q : ℂ) = -Complex.I := by
    rw [positiveLoop_apply, hq]
    exact phase_threeQuarter
  unfold rawDiff
  rw [cut_on_lift, cut_curve]
  change (closedLoopMap (based m) ((loopLift : ℝ) : LoopCircle)).1 - cutPoint m 0 = _
  rw [closedLoopMap_apply, projected_on_cut,
    on_circle loopLift (by norm_num [loopLift]) (by norm_num [loopLift])]
  have hh (z : Circle) (hz : (z : ℂ) = -Complex.I) :
      (![cutAxis m, (circleAround 0 z).1 0, (circleAround 0 z).1 1] : Space) -
        cutPoint m 0 = (1/4 : ℝ) • negZ := by
    funext i
    fin_cases i <;> norm_num [cutPoint, cutY, circleAround, hz, meridianRadius, negZ]
  exact hh _ hp

private theorem gauss_root (m : ℕ) :
    (orderedGauss m (based m) (root m) : E3) =
      ‖versionCoordinates .positive negZ‖⁻¹ • versionCoordinates .positive negZ := by
  rw [gauss_at, rawDiff_root, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/4), smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr direction_ne_zero]

private theorem unique_root (m : ℕ) (p : Torus)
    (h : (orderedGauss m (based m) p : E3) =
      ‖versionCoordinates .positive negZ‖⁻¹ • versionCoordinates .positive negZ) :
    p = root m := by
  let d := rawDiff m p
  let a := ‖versionCoordinates .positive d‖⁻¹
  let e := ‖versionCoordinates .positive negZ‖⁻¹
  have ha : 0 < a := by
    apply inv_pos.mpr (norm_pos_iff.mpr _)
    intro hd
    exact rawDiff_ne m p ((versionCoordinates .positive).injective
      (hd.trans (map_zero (versionCoordinates .positive)).symm))
  have he : 0 < e := inv_pos.mpr (norm_pos_iff.mpr direction_ne_zero)
  have hd : a • d = e • negZ := (versionCoordinates .positive).injective (by
    simpa only [map_smul] using (gauss_at m p).symm.trans h)
  have hdx : d 0 = 0 := by
    have hc := congrFun hd (0 : Fin 3)
    change a * (d 0) = e * 0 at hc
    rcases mul_eq_zero.mp (hc.trans (mul_zero e)) with h0 | h0
    · exact (ha.ne' h0).elim
    · exact h0
  have hdy : d 1 = 0 := by
    have hc := congrFun hd (1 : Fin 3)
    change a * (d 1) = e * 0 at hc
    rcases mul_eq_zero.mp (hc.trans (mul_zero e)) with h0 | h0
    · exact (ha.ne' h0).elim
    · exact h0
  have hdz : d 2 < 0 := by
    have hc := congrFun hd (2 : Fin 3)
    change a * (d 2) = e * (-1) at hc
    by_contra! hh
    linarith [mul_nonneg ha.le hh]
  obtain ⟨t, ht⟩ := unitInterval_coe_surjective p.2
  let z := closedLoopMap positiveLoop p.1
  have hcomp : (closedLoopMap (based m) p.2).1 =
      ![cutAxis m, (meridianLoop 0 t).1 0, (meridianLoop 0 t).1 1] := by
    rw [← ht, closedLoopMap_apply, projected_on_cut]
  have hcut : circleCurve m z ∈ cutPlane m := by
    change _ = cutAxis m
    change (closedLoopMap (based m) p.2).1 0 - circleCurve m z 0 = 0 at hdx
    rw [hcomp] at hdx
    exact (sub_eq_zero.mp hdx).symm
  have him : circleCurve m z ∈ range (cutPoint m) := by
    rw [← circle_image_cut]
    exact ⟨⟨z, rfl⟩, hcut⟩
  obtain ⟨j, hj⟩ := him
  change (closedLoopMap (based m) p.2).1 1 - circleCurve m z 1 = 0 at hdy
  change (closedLoopMap (based m) p.2).1 2 - circleCurve m z 2 < 0 at hdz
  rw [hcomp, ← hj] at hdy hdz
  have hy : (meridianLoop 0 t).1 0 = cutY j := sub_eq_zero.mp hdy
  have hz : (meridianLoop 0 t).1 1 < 0 := by simpa [cutPoint] using hdz
  obtain ⟨ha', hb'⟩ := negative_in_circle t hz
  rw [on_circle t ha' hb'] at hy hz
  obtain ⟨hj0, hp⟩ := quarter_phase _ j hy hz
  have hphase := phase_time_unique _ hp
  change 4 * (t : ℝ) - 2 = 3/4 at hphase
  have htime : (t : ℝ) = 11/16 := by linarith
  have hsource : closedLoopMap positiveLoop p.1 = cutSource m 0 := by
    apply (circleCurve_isSmoothEmbedding m).2.injective
    rw [hj0] at hj
    exact hj.symm.trans (cut_curve m).symm
  exact Prod.ext (knot_quotient_unique m p.1 hsource)
    (ht.symm.trans (congrArg (fun v : ℝ => (v : LoopCircle)) htime))

private theorem raw_clock_collar (m : ℕ) (u : ℝ) (h : |u - cutClock m 0| < 1/2) :
    u ∈ Ico 0 (period m) ∧ rawCurve m u = ![u, 1, 0] := by
  have hw := width_ge_two m
  have hu := abs_lt.mp h
  norm_num [cutClock] at hu
  have hrun : u ∈ runInterval m 0 := by
    norm_num [runInterval, runStart, runEnd, cornerStart, cornerTime, radius]
    constructor <;> linarith [hu.1, hu.2]
  have hc : correction m 0 (u - 1) = 0 := by
    apply correction_zero_collar
    right
    have he := hu.1
    unfold width at he
    linarith
  refine ⟨⟨by linarith [hu.1], by unfold period; linarith [hu.2]⟩, ?_⟩
  rw [rawCurve_eq_runPoint m 0 u hrun]
  change ![u, 1, 0] + correction m 0 (u - 1) = _
  rw [hc, add_zero]

private theorem raw_clock_formula (m : ℕ) (s t : unitInterval)
    (hs : |period m * (s : ℝ) - cutClock m 0| < 1/2)
    (ha : (1/2 : ℝ) < (t : ℝ)) (hb : (t : ℝ) ≤ 3/4) :
    rawDiff m (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) =
      ![cutClock m 0 - period m * (s : ℝ),
        (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
        (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))] := by
  obtain ⟨hm, hraw⟩ := raw_clock_collar m (period m * (s : ℝ)) hs
  have hsc : circleCurve m (positiveLoop s) = ![period m * (s : ℝ), 1, 0] := by
    rw [positiveLoop_apply, show 2 * Real.pi * (s : ℝ) =
      2 * Real.pi / period m * (period m * (s : ℝ)) by
        field_simp [(period_pos m).ne'],
      circleCurve_scaled_exp m _ hm, hraw]
  let θ := 2 * Real.pi * (4 * (t : ℝ) - 2)
  have hphase : positiveLoop (phaseTime t ha.le hb) = Circle.exp θ := rfl
  have hre : (Circle.exp θ : ℂ).re = Real.cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp θ : ℂ).im = Real.sin θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hc : (circleAround 0 (Circle.exp θ)).1 =
      ![1 + (1/4) * Real.cos θ, (1/4) * Real.sin θ] := by
    change ![1 + (1/4) * (Circle.exp θ : ℂ).re, (1/4) * (Circle.exp θ : ℂ).im] = _
    rw [hre, him]
  change (closedLoopMap (based m) ((t : ℝ) : LoopCircle)).1 -
    circleCurve m (closedLoopMap positiveLoop ((s : ℝ) : LoopCircle)) = _
  rw [closedLoopMap_apply, closedLoopMap_apply, hsc, projected_on_cut,
    on_circle t ha hb, hphase, hc]
  funext i
  fin_cases i <;> norm_num [cutAxis, cutClock] <;> ring

theorem original_based_meridian_negative_ray_unique :
  ∀ (m : ℕ),
    let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
      (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
    let r : Torus :=
      ((((cutClock m 0 / period m : ℝ)) : LoopCircle), (((11/16 : ℝ)) : LoopCircle))
    let v : E3 := versionCoordinates .positive (![0, 0, -1] : Space)
    (closedLoopMap positiveLoop r.1 = cutSource m 0) ∧
    (∀ p : Torus, ((orderedGauss m γ p : E3) = ‖v‖⁻¹ • v) ↔ p = r) ∧
    (∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
      (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
      let w : Space := ![cutClock m 0 - period m * (s : ℝ),
        (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
        (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
      (orderedGauss m γ (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : E3) =
        ‖versionCoordinates .positive w‖⁻¹ • versionCoordinates .positive w) ∧
    actualComplementGaussCharacter m (complementMeridian (positiveRepresentative m)) =
      Multiplicative.ofAdd (gaussCoordinate (orderedGauss m γ)) := by
  intro m
  refine ⟨cut_on_lift m, fun p => ⟨unique_root m p, ?_⟩, ?_, ?_⟩
  · intro hp
    change p = root m at hp
    rw [hp]
    exact gauss_root m
  · intro s t hs ha hb
    have he := gauss_at m (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))
    rw [raw_clock_formula m s t hs ha hb] at he
    exact he
  · change actualComplementGaussCharacter m (complementMeridian (positiveRepresentative m)) =
      Multiplicative.ofAdd (gaussCoordinate (orderedGauss m (based m)))
    let a : SpatialGroup m := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (based m))
    have hclass : positiveBoundaryGroupEquiv m a = complementMeridian (positiveRepresentative m) :=
      based_class m
    have hinv : (positiveBoundaryGroupEquiv m).symm.toMonoidHom
        (positiveBoundaryGroupEquiv m a) = a :=
      (positiveBoundaryGroupEquiv m).symm_apply_apply a
    rw [← hclass, actualComplementGaussCharacter, MonoidHom.comp_apply, hinv]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
