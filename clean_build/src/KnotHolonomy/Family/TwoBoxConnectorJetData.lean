import KnotHolonomy.Family.TwoBoxConnectorArcData
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Actual boxed source strips, finite endpoint jets and quarter collars

All statements concern the actual frozen G/H connector pullbacks. Box-side
strips are one-sided; equal finite jets do not identify full connector germs.
No movie, ambient equivalence or named Conway identity is assumed.
-/
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxConnectorJetData
open DoubleTwistLayout DoubleTwistCurve TwoBoxConnectorArcData
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual positive source width inside each adjacent whole closed box. -/
def boxSideCollar (m : ℕ) (j : Fin 4) : ℝ :=
  min (1/2) (width m/(2*TwoBoxSourceClock.connectorLength m j))

theorem boxSideCollar_pos (m : ℕ) (j : Fin 4) : 0<boxSideCollar m j :=
  lt_min (by norm_num) (div_pos (TwoBoxFamilyCoordinates.width_positive m)
    (mul_pos (by norm_num) (oldLength_pos m j)))

theorem boxSideCollar_le_half (m : ℕ) (j : Fin 4) : boxSideCollar m j≤1/2 := min_le_left _ _

theorem boxSideCollar_scaled_bound (m : ℕ) (j : Fin 4) :
    (TwoBoxSourceClock.connectorLength m j/width m)*boxSideCollar m j≤1/2 := by
  have ha := div_pos (oldLength_pos m j) (TwoBoxFamilyCoordinates.width_positive m)
  have h := mul_le_mul_of_nonneg_left (min_le_right (1/2:ℝ)
    (width m/(2*TwoBoxSourceClock.connectorLength m j))) ha.le
  have he : (TwoBoxSourceClock.connectorLength m j/width m)*
      (width m/(2*TwoBoxSourceClock.connectorLength m j))=1/2 := by
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m,(oldLength_pos m j).ne']
  simpa only [boxSideCollar,he] using h

/-- Literal physical directions of the preceding and following strand traversals. -/
def startDirection : Fin 4→ℝ := ![1,-1,-1,1]
def endDirection : Fin 4→ℝ := ![-1,-1,1,1]

def startBoxSourceParameter (m : ℕ) (j : Fin 4) (s : ℝ) : ℝ :=
  startBoxParameter j+startDirection j*(TwoBoxSourceClock.connectorLength m j/width m*s)
def endBoxSourceParameter (m : ℕ) (j : Fin 4) (s : ℝ) : ℝ :=
  endBoxParameter j+endDirection j*(TwoBoxSourceClock.connectorLength m j/width m*(s-1))

private theorem start_scaled_source_mem (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) :
    TwoBoxSourceClock.connectorLength m j/width m*s∈Icc (-1/2:ℝ) 0 := by
  have ha := div_pos (oldLength_pos m j) (TwoBoxFamilyCoordinates.width_positive m)
  have hlo := mul_le_mul_of_nonneg_left hs.1 ha.le
  have hhi := mul_le_mul_of_nonneg_left hs.2 ha.le
  have hb := boxSideCollar_scaled_bound m j
  rw [mul_neg] at hlo
  rw [mul_zero] at hhi
  exact ⟨by linarith,hhi⟩

private theorem end_scaled_source_mem (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc 1 (1+boxSideCollar m j)) :
    TwoBoxSourceClock.connectorLength m j/width m*(s-1)∈Icc (0:ℝ) (1/2) := by
  have ha := div_pos (oldLength_pos m j) (TwoBoxFamilyCoordinates.width_positive m)
  have hlo := mul_nonneg ha.le (sub_nonneg.mpr hs.1)
  have hhi := mul_le_mul_of_nonneg_left (show s-1≤boxSideCollar m j by linarith [hs.2]) ha.le
  exact ⟨hlo,hhi.trans (boxSideCollar_scaled_bound m j)⟩

theorem startBoxSourceParameter_mem (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) : startBoxSourceParameter m j s∈Icc (0:ℝ) 1 := by
  have h := start_scaled_source_mem m j hs
  fin_cases j
  all_goals dsimp only at h
  all_goals norm_num [startBoxSourceParameter,startBoxParameter,startDirection,TwoBoxSourceClock.connectorLength] at h ⊢
  all_goals constructor <;> linarith [h.1,h.2]

theorem endBoxSourceParameter_mem (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc 1 (1+boxSideCollar m j)) : endBoxSourceParameter m j s∈Icc (0:ℝ) 1 := by
  have h := end_scaled_source_mem m j hs
  fin_cases j
  all_goals dsimp only at h
  all_goals norm_num [endBoxSourceParameter,endBoxParameter,endDirection,TwoBoxSourceClock.connectorLength] at h ⊢
  all_goals constructor <;> linarith [h.1,h.2]

/-- Exact all-real left clock dictionary, with no period shift. -/
theorem oldClock_startBox (m : ℕ) (j : Fin 4) (s : ℝ) :
    oldClock m j s=TwoBoxFamilyCoordinates.oldBoxClock m (startBox j).1 (startBox j).2
      (startBoxSourceParameter m j s) := by
  rw [TwoBoxFamilyCoordinates.oldBoxClock_affine]
  fin_cases j <;> norm_num [oldClock,startBoxSourceParameter,startBox,startBoxParameter,startDirection,
    TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,
    DoubleTwistCrossingIndex.physicalBoxTraversal,boxStart,boxOrientation]
  all_goals field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
  all_goals ring

/-- Exact all-real right clock dictionary includes +P at the top end. -/
theorem oldClock_endBox_add_period (m : ℕ) (j : Fin 4) (s : ℝ) :
    oldClock m j s=TwoBoxFamilyCoordinates.oldBoxClock m (endBox j).1 (endBox j).2
      (endBoxSourceParameter m j s)+(endPeriodCount j:ℝ)*period m := by
  rw [TwoBoxFamilyCoordinates.oldBoxClock_affine]
  fin_cases j <;> norm_num [oldClock,endBoxSourceParameter,endBox,endBoxParameter,endDirection,
    endPeriodCount,TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,
    DoubleTwistCrossingIndex.physicalBoxTraversal,boxStart,boxOrientation,period]
  all_goals field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
  all_goals ring

/-- The top end real clocks differ by a full positive period, including outside source. -/
theorem oldClock_top_end_add_period (m : ℕ) (s : ℝ) :
    oldClock m 3 s=TwoBoxFamilyCoordinates.oldBoxClock m 0 0 (endBoxSourceParameter m 3 s)+period m := by
  simpa [endBox,endPeriodCount] using oldClock_endBox_add_period m 3 s

theorem sourcePoint_startBox (m : ℕ) (j : Fin 4) (s : ℝ) :
    sourcePoint m j s=Circle.exp (2*Real.pi/period m*
      TwoBoxFamilyCoordinates.oldBoxClock m (startBox j).1 (startBox j).2 (startBoxSourceParameter m j s)) := by
  rw [sourcePoint,oldClock_startBox]

/-- Only Circle exponentiation cancels the exact integer period shift. -/
theorem sourcePoint_endBox (m : ℕ) (j : Fin 4) (s : ℝ) :
    sourcePoint m j s=Circle.exp (2*Real.pi/period m*
      TwoBoxFamilyCoordinates.oldBoxClock m (endBox j).1 (endBox j).2 (endBoxSourceParameter m j s)) := by
  apply Circle.exp_eq_exp.mpr
  refine ⟨endPeriodCount j,?_⟩
  rw [oldClock_endBox_add_period]
  field_simp [(period_pos m).ne']

theorem sourcePoint_top_outside (m : ℕ) (s : ℝ) :
    sourcePoint m 3 s=Circle.exp (2*Real.pi/period m*
      TwoBoxFamilyCoordinates.oldBoxClock m 0 0 (endBoxSourceParameter m 3 s)) := by
  simpa [endBox] using sourcePoint_endBox m 3 s

/-- Actual equality on the nondegenerate preceding BOX side, not the full connector germ. -/
theorem gamma_boxSide_left (m : ℕ) (j : Fin 4) :
    EqOn (gamma0 m j) (gamma1 m j) (Icc (-boxSideCollar m j) 0) := by
  intro s hs
  change postFlowCircle m (sourcePoint m j s)=targetCircle m (sourcePoint m j s)
  rw [sourcePoint_startBox]
  exact circles_eq_on_box m _ _ (startBoxSourceParameter_mem m j hs)

/-- Actual equality on the following BOX side, including the genuine top source wrap. -/
theorem gamma_boxSide_right (m : ℕ) (j : Fin 4) :
    EqOn (gamma0 m j) (gamma1 m j) (Icc 1 (1+boxSideCollar m j)) := by
  intro s hs
  change postFlowCircle m (sourcePoint m j s)=targetCircle m (sourcePoint m j s)
  rw [sourcePoint_endBox]
  exact circles_eq_on_box m _ _ (endBoxSourceParameter_mem m j hs)

private theorem iteratedDeriv_smooth (f : ℝ→R3) (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv r f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv r hf

private theorem iteratedDeriv_eqOn_closed {f g : ℝ→R3} {a b : ℝ}
    (hab : a<b) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g (Icc a b)) (r : ℕ) : EqOn (iteratedDeriv r f) (iteratedDeriv r g) (Icc a b) := by
  induction r with
  | zero => simpa only [iteratedDeriv_zero] using he
  | succ r ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    intro s hs
    exact DoubleTwistEmbedding.deriv_eq_of_eqOn_Icc hab (iteratedDeriv_smooth f hf r)
      (iteratedDeriv_smooth g hg r) ih hs

theorem gamma_iteratedDeriv_boxSide_left (m : ℕ) (j : Fin 4) (r : ℕ) :
    EqOn (iteratedDeriv r (gamma0 m j)) (iteratedDeriv r (gamma1 m j))
      (Icc (-boxSideCollar m j) 0) :=
  iteratedDeriv_eqOn_closed (by linarith [boxSideCollar_pos m j])
    (gamma0_smooth m j) (gamma1_smooth m j) (gamma_boxSide_left m j) r

theorem gamma_iteratedDeriv_boxSide_right (m : ℕ) (j : Fin 4) (r : ℕ) :
    EqOn (iteratedDeriv r (gamma0 m j)) (iteratedDeriv r (gamma1 m j))
      (Icc 1 (1+boxSideCollar m j)) :=
  iteratedDeriv_eqOn_closed (by linarith [boxSideCollar_pos m j])
    (gamma0_smooth m j) (gamma1_smooth m j) (gamma_boxSide_right m j) r

/-- Every finite ordinary source jet matches; no full germ equality is inferred. -/
theorem gamma_endpoint_iteratedDeriv (m : ℕ) (j : Fin 4) (r : ℕ) (e : Fin 2) :
    iteratedDeriv r (gamma0 m j) (e.val:ℝ)=iteratedDeriv r (gamma1 m j) (e.val:ℝ) := by
  fin_cases e
  · norm_num
    exact gamma_iteratedDeriv_boxSide_left m j r ⟨by linarith [boxSideCollar_pos m j],le_rfl⟩
  · norm_num
    exact gamma_iteratedDeriv_boxSide_right m j r ⟨le_rfl,by linarith [boxSideCollar_pos m j]⟩

theorem start_collar_clock_mem_run_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    TwoBoxSourceClock.connectorStart m j+r∈DoubleTwistIntervals.runInterval m (startRun j) := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
    DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,
    cornerTime,radius,startRun,TwoBoxSourceClock.connectorStart,period] <;>
    constructor <;> linarith [hr.1,hr.2]

theorem end_collar_clock_mem_run_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-r∈
      DoubleTwistIntervals.runInterval m (endRun j) := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
    DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,
    cornerTime,radius,endRun,TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,period] <;>
    constructor <;> linarith [hr.1,hr.2]

theorem baseline_start_collar_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    baseline m (TwoBoxSourceClock.connectorStart m j+r)=oldStartCollarPoint m j r := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m (startRun j) _ (start_collar_clock_mem_run_quarter m j hr)]
  fin_cases j <;> ext i <;> fin_cases i <;> norm_num [DoubleTwistPieceData.runAffine,
    startRun,TwoBoxSourceClock.connectorStart,oldStartCollarPoint] <;> ring

theorem baseline_end_collar_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    baseline m (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-r)=oldEndCollarPoint m j r := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m (endRun j) _ (end_collar_clock_mem_run_quarter m j hr)]
  fin_cases j <;> ext i <;> fin_cases i <;> norm_num [DoubleTwistPieceData.runAffine,
    endRun,TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,oldEndCollarPoint,period] <;> ring

private theorem oldStartCollar_motion_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldStartCollarPoint m j r)=newStartCollarPoint m j r := by
  have hw := width_ge_two m
  fin_cases j
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldStartCollarPoint m 0 r)=newStartCollarPoint m 0 r
    have hp : oldStartCollarPoint m 0 r∈TwoBoxLeftBoxMotion.leftFatBox m := by
      norm_num [oldStartCollarPoint,TwoBoxLeftBoxMotion.leftFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_K_fatBox_final m hp,TwoBoxFamilyCoordinates.leftAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldStartCollarPoint,newStartCollarPoint]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldStartCollarPoint m 1 r)=newStartCollarPoint m 1 r
    have hp : oldStartCollarPoint m 1 r∈TwoBoxRightBoxMotion.shrinkBox m := by
      rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox]
      norm_num [oldStartCollarPoint,TwoBoxLeftBoxMotion.rightFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_L_fatBox_final m hp,TwoBoxFamilyCoordinates.rightAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldStartCollarPoint,newStartCollarPoint]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldStartCollarPoint m 2 r)=newStartCollarPoint m 2 r
    have hp : oldStartCollarPoint m 2 r∈TwoBoxLeftBoxMotion.leftFatBox m := by
      norm_num [oldStartCollarPoint,TwoBoxLeftBoxMotion.leftFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_K_fatBox_final m hp,TwoBoxFamilyCoordinates.leftAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldStartCollarPoint,newStartCollarPoint]
    ring
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldStartCollarPoint m 3 r)=newStartCollarPoint m 3 r
    have hp : oldStartCollarPoint m 3 r∈TwoBoxRightBoxMotion.shrinkBox m := by
      rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox]
      norm_num [oldStartCollarPoint,TwoBoxLeftBoxMotion.rightFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_L_fatBox_final m hp,TwoBoxFamilyCoordinates.rightAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldStartCollarPoint,newStartCollarPoint]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring

private theorem oldEndCollar_motion_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldEndCollarPoint m j r)=newEndCollarPoint m j r := by
  have hw := width_ge_two m
  fin_cases j
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldEndCollarPoint m 0 r)=newEndCollarPoint m 0 r
    have hp : oldEndCollarPoint m 0 r∈TwoBoxRightBoxMotion.shrinkBox m := by
      rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox]
      norm_num [oldEndCollarPoint,TwoBoxLeftBoxMotion.rightFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_L_fatBox_final m hp,TwoBoxFamilyCoordinates.rightAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldEndCollarPoint,newEndCollarPoint]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldEndCollarPoint m 1 r)=newEndCollarPoint m 1 r
    have hp : oldEndCollarPoint m 1 r∈TwoBoxLeftBoxMotion.leftFatBox m := by
      norm_num [oldEndCollarPoint,TwoBoxLeftBoxMotion.leftFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_K_fatBox_final m hp,TwoBoxFamilyCoordinates.leftAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldEndCollarPoint,newEndCollarPoint]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldEndCollarPoint m 2 r)=newEndCollarPoint m 2 r
    have hp : oldEndCollarPoint m 2 r∈TwoBoxRightBoxMotion.shrinkBox m := by
      rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox]
      norm_num [oldEndCollarPoint,TwoBoxLeftBoxMotion.rightFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_L_fatBox_final m hp,TwoBoxFamilyCoordinates.rightAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldEndCollarPoint,newEndCollarPoint]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · change TwoBoxRightBoxMotion.twoBoxMotion m 1 (oldEndCollarPoint m 3 r)=newEndCollarPoint m 3 r
    have hp : oldEndCollarPoint m 3 r∈TwoBoxLeftBoxMotion.leftFatBox m := by
      norm_num [oldEndCollarPoint,TwoBoxLeftBoxMotion.leftFatBox]
      constructor <;> linarith [hr.1,hr.2]
    rw [TwoBoxRightBoxMotion.twoBoxMotion_K_fatBox_final m hp,TwoBoxFamilyCoordinates.leftAffine_apply]
    ext i
    fin_cases i <;> norm_num [oldEndCollarPoint,newEndCollarPoint]
    ring

theorem start_collar_source_mem_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    r/TwoBoxSourceClock.connectorLength m j∈Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg hr.1 (oldLength_pos m j).le,
    (div_le_one₀ (oldLength_pos m j)).2 (by linarith [hr.2,TwoBoxSourceClock.connectorLength_ge_four m j])⟩

theorem end_collar_source_mem_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    1-r/TwoBoxSourceClock.connectorLength m j∈Icc (0:ℝ) 1 := by
  have h := start_collar_source_mem_quarter m j hr
  constructor <;> linarith [h.1,h.2]

theorem gamma0_start_collar_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    gamma0 m j (r/TwoBoxSourceClock.connectorLength m j)=newStartCollarPoint m j r := by
  have hc : oldClock m j (r/TwoBoxSourceClock.connectorLength m j)=TwoBoxSourceClock.connectorStart m j+r := by
    unfold oldClock
    field_simp [(oldLength_pos m j).ne']
  rw [gamma0_eq_motion_baseline m j (start_collar_source_mem_quarter m j hr),hc,
    baseline_start_collar_quarter m j hr,oldStartCollar_motion_quarter m j hr]

theorem gamma0_end_collar_quarter (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/4)) :
    gamma0 m j (1-r/TwoBoxSourceClock.connectorLength m j)=newEndCollarPoint m j r := by
  have hc : oldClock m j (1-r/TwoBoxSourceClock.connectorLength m j)=
      TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-r := by
    unfold oldClock
    field_simp [(oldLength_pos m j).ne']
    ring
  rw [gamma0_eq_motion_baseline m j (end_collar_source_mem_quarter m j hr),hc,
    baseline_end_collar_quarter m j hr,oldEndCollar_motion_quarter m j hr]


/-- Literal independent closed-box point at its actual normalized physical source. -/
def boxPoint (m : ℕ) (p i : Fin 2) (u : ℝ) : R3 :=
  TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
    (Circle.exp (2*Real.pi/28*TwoBoxFamilyCoordinates.newBoxClock p i u))

theorem boxPoint_left (m : ℕ) (i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    boxPoint m 0 i u=TwoBoxTangleClosure.leftBox (IntegerTwistTangle.decreasingWord m) i u :=
  TwoBoxFamilyCoordinates.newCircle_leftBox m i hu

theorem boxPoint_right (m : ℕ) (i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    boxPoint m 1 i u=TwoBoxTangleClosure.rightBox (IntegerTwistTangle.decreasingWord m) i u :=
  TwoBoxFamilyCoordinates.newCircle_rightBox m i hu

theorem boxPoint_left_core (m : ℕ) (i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    boxPoint m 0 i u 0∈Icc (-4:ℝ) (-2) ∧ boxPoint m 0 i u 1∈Icc (-1:ℝ) 1 := by
  rw [boxPoint_left m i hu]
  exact TwoBoxTangleClosure.leftBox_bounds _ i hu

theorem boxPoint_right_core (m : ℕ) (i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    boxPoint m 1 i u 0∈Icc (2:ℝ) 4 ∧ boxPoint m 1 i u 1∈Icc (-1:ℝ) 1 := by
  rw [boxPoint_right m i hu]
  exact TwoBoxTangleClosure.rightBox_bounds _ i hu

def groundBoxPoint (m : ℕ) (p i : Fin 2) (u : ℝ) : R3 :=
  ![boxPoint m p i u 0,boxPoint m p i u 1,0]

theorem groundBoxPoint_project (m : ℕ) (p i : Fin 2) (u : ℝ) :
    projectedPlane (groundBoxPoint m p i u)=projectedPlane (boxPoint m p i u) := by
  ext a
  fin_cases a <;> rfl

theorem groundBoxPoint_leftImage (m : ℕ) (i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    groundBoxPoint m 0 i u∈leftImageFat m := by
  rw [leftImageFat_coordinates]
  have hb := boxPoint_left_core m i hu
  have ha : 0<1/(2*width m) := div_pos (by norm_num)
    (mul_pos (by norm_num) (TwoBoxFamilyCoordinates.width_positive m))
  change _∧_∧((0:ℝ)∈Icc (-5/4) (5/4))
  refine ⟨⟨by change -4-1/(2*width m)≤boxPoint m 0 i u 0;linarith [hb.1.1],
    by change boxPoint m 0 i u 0≤-2+1/(2*width m);linarith [hb.1.2]⟩,
    ⟨by change -5/4≤boxPoint m 0 i u 1;linarith [hb.2.1],
      by change boxPoint m 0 i u 1≤5/4;linarith [hb.2.2]⟩,by norm_num⟩

theorem groundBoxPoint_rightImage (m : ℕ) (i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    groundBoxPoint m 1 i u∈rightImageFat m := by
  rw [rightImageFat_coordinates]
  have hb := boxPoint_right_core m i hu
  have ha : 0<1/(2*width m) := div_pos (by norm_num)
    (mul_pos (by norm_num) (TwoBoxFamilyCoordinates.width_positive m))
  change _∧_∧((0:ℝ)∈Icc (-5/4) (5/4))
  refine ⟨⟨by change 7/4≤boxPoint m 1 i u 0;linarith [hb.1.1],
    by change boxPoint m 1 i u 0≤17/4;linarith [hb.1.2]⟩,
    ⟨by change -1-1/(2*width m)≤boxPoint m 1 i u 1;linarith [hb.2.1],
      by change boxPoint m 1 i u 1≤1+1/(2*width m);linarith [hb.2.2]⟩,by norm_num⟩

private theorem quarter_scale_bounds (m : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    0<2*r/width m ∧ 2*r/width m≤1/4 := by
  refine ⟨div_pos (mul_pos (by norm_num) hr.1) (TwoBoxFamilyCoordinates.width_positive m),?_⟩
  apply (div_le_iff₀ (TwoBoxFamilyCoordinates.width_positive m)).2
  linarith [width_ge_two m,hr.2]

theorem newStartCollarPoint_project_ne_box (m : ℕ) (j : Fin 4) (p i : Fin 2)
    {r u : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) (hu : u∈Icc (0:ℝ) 1) :
    projectedPlane (newStartCollarPoint m j r)≠projectedPlane (boxPoint m p i u) := by
  have ha := quarter_scale_bounds m hr
  fin_cases p
  · change projectedPlane (newStartCollarPoint m j r)≠projectedPlane (boxPoint m 0 i u)
    intro he
    have hx := congrFun he 0
    have hy := congrFun he 1
    have hb := boxPoint_left_core m i hu
    fin_cases j
    all_goals dsimp only at hx hy
    all_goals norm_num [newStartCollarPoint,projectedPlane] at hx
    all_goals norm_num [newStartCollarPoint,projectedPlane] at hy
    all_goals linarith [hb.1.1,hb.1.2,hb.2.1,hb.2.2,ha.1,ha.2]
  · change projectedPlane (newStartCollarPoint m j r)≠projectedPlane (boxPoint m 1 i u)
    intro he
    have hx := congrFun he 0
    have hy := congrFun he 1
    have hb := boxPoint_right_core m i hu
    fin_cases j
    all_goals dsimp only at hx hy
    all_goals norm_num [newStartCollarPoint,projectedPlane] at hx
    all_goals norm_num [newStartCollarPoint,projectedPlane] at hy
    all_goals linarith [hb.1.1,hb.1.2,hb.2.1,hb.2.2,ha.1,ha.2]

theorem newEndCollarPoint_project_ne_box (m : ℕ) (j : Fin 4) (p i : Fin 2)
    {r u : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) (hu : u∈Icc (0:ℝ) 1) :
    projectedPlane (newEndCollarPoint m j r)≠projectedPlane (boxPoint m p i u) := by
  have ha := quarter_scale_bounds m hr
  fin_cases p
  · change projectedPlane (newEndCollarPoint m j r)≠projectedPlane (boxPoint m 0 i u)
    intro he
    have hx := congrFun he 0
    have hy := congrFun he 1
    have hb := boxPoint_left_core m i hu
    fin_cases j
    all_goals dsimp only at hx hy
    all_goals norm_num [newEndCollarPoint,projectedPlane] at hx
    all_goals norm_num [newEndCollarPoint,projectedPlane] at hy
    all_goals linarith [hb.1.1,hb.1.2,hb.2.1,hb.2.2,ha.1,ha.2]
  · change projectedPlane (newEndCollarPoint m j r)≠projectedPlane (boxPoint m 1 i u)
    intro he
    have hx := congrFun he 0
    have hy := congrFun he 1
    have hb := boxPoint_right_core m i hu
    fin_cases j
    all_goals dsimp only at hx hy
    all_goals norm_num [newEndCollarPoint,projectedPlane] at hx
    all_goals norm_num [newEndCollarPoint,projectedPlane] at hy
    all_goals linarith [hb.1.1,hb.1.2,hb.2.1,hb.2.2,ha.1,ha.2]

/-- Complete interior-source projected exclusion, including both quarter-trim boundaries. -/
theorem gamma0_project_ne_closed_box (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    projectedPlane (gamma0 m j s)≠projectedPlane (boxPoint m p i u) := by
  let d := TwoBoxSourceClock.connectorLength m j
  have hd : 0<d := oldLength_pos m j
  by_cases hstart : d*s≤1/4
  · have hr : d*s∈Ioc (0:ℝ) (1/4) := ⟨mul_pos hd hs.1,hstart⟩
    have h := gamma0_start_collar_quarter m j ⟨hr.1.le,hr.2⟩
    have he : d*s/d=s := by field_simp [hd.ne']
    rw [he] at h
    rw [h]
    exact newStartCollarPoint_project_ne_box m j p i hr hu
  · by_cases hend : d*(1-s)≤1/4
    · have hr : d*(1-s)∈Ioc (0:ℝ) (1/4) := ⟨mul_pos hd (sub_pos.mpr hs.2),hend⟩
      have h := gamma0_end_collar_quarter m j ⟨hr.1.le,hr.2⟩
      have he : 1-d*(1-s)/d=s := by field_simp [hd.ne'];ring
      rw [he] at h
      rw [h]
      exact newEndCollarPoint_project_ne_box m j p i hr hu
    · have hsTrim : s∈Ioo (trimFraction m j) (1-trimFraction m j) := by
        have hlo : 1/(4*d)<s := (div_lt_iff₀ (mul_pos (by norm_num) hd)).2 (by nlinarith [not_le.mp hstart])
        have hhi : 1/(4*d)<1-s := (div_lt_iff₀ (mul_pos (by norm_num) hd)).2 (by nlinarith [not_le.mp hend])
        exact ⟨hlo,by change s<1-1/(4*d);linarith⟩
      intro he
      fin_cases p
      · change projectedPlane (gamma0 m j s)=projectedPlane (boxPoint m 0 i u) at he
        apply gamma0_trimmed_project_ne_leftImage m j hsTrim (groundBoxPoint_leftImage m i hu)
        exact he.trans (groundBoxPoint_project m 0 i u).symm
      · change projectedPlane (gamma0 m j s)=projectedPlane (boxPoint m 1 i u) at he
        apply gamma0_trimmed_project_ne_rightImage m j hsTrim (groundBoxPoint_rightImage m i hu)
        exact he.trans (groundBoxPoint_project m 1 i u).symm

/-- Literal target-circle closed-box value, with actual source diffeomorphism. -/
theorem targetCircle_boxPoint (m : ℕ) (p i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    targetCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u))=boxPoint m p i u := by
  rw [targetCircle,TwoBoxSourceClock.sourceDiffeomorph_oldBoxClock m p i hu]
  rfl

theorem gamma1_ne_boxPoint_interior (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) : gamma1 m j s≠boxPoint m p i u := by
  rw [←targetCircle_boxPoint m p i hu]
  exact gamma1_ne_targetBox_interior m j p i hs hu

private theorem actual_project_eq (q : R3) : TwoBoxProjection.project q=projectedPlane q := by
  ext a
  fin_cases a <;> rfl

/-- Existing actual independent projected contact laws force genuine spatial contact. -/
theorem actualConnection_project_box_lift (m : ℕ) (j : Fin 4) (p i : Fin 2) {a u : ℝ}
    (ha : a∈Icc (0:ℝ) (TwoBoxSourceClock.targetLength j)) (hu : u∈Icc (0:ℝ) 1)
    (he : projectedPlane (TwoBoxClosedCurve.actualConnection j a)=projectedPlane (boxPoint m p i u)) :
    TwoBoxClosedCurve.actualConnection j a=boxPoint m p i u := by
  rw [←actual_project_eq,←actual_project_eq] at he
  fin_cases p
  · change TwoBoxClosedCurve.actualConnection j a=boxPoint m 0 i u
    change TwoBoxProjection.project (TwoBoxClosedCurve.actualConnection j a)=TwoBoxProjection.project (boxPoint m 0 i u) at he
    rw [boxPoint_left m i hu] at he ⊢
    fin_cases j
    all_goals norm_num [TwoBoxSourceClock.targetLength] at ha
    · exact TwoBoxProjection.upper_project_left_lift _ i ha hu he
    · exact TwoBoxProjection.lower_project_left_lift _ i ha hu he
    · exact TwoBoxProjection.bottom_project_left_lift _ i ha hu he
    · exact TwoBoxProjection.top_project_left_lift _ i ha hu he
  · change TwoBoxClosedCurve.actualConnection j a=boxPoint m 1 i u
    change TwoBoxProjection.project (TwoBoxClosedCurve.actualConnection j a)=TwoBoxProjection.project (boxPoint m 1 i u) at he
    rw [boxPoint_right m i hu] at he ⊢
    fin_cases j
    all_goals norm_num [TwoBoxSourceClock.targetLength] at ha
    · exact TwoBoxProjection.upper_project_right_lift _ i ha hu he
    · exact TwoBoxProjection.lower_project_right_lift _ i ha hu he
    · exact TwoBoxProjection.bottom_project_right_lift _ i ha hu he
    · exact TwoBoxProjection.top_project_right_lift _ i ha hu he

/-- Complete target interior-source projected exclusion for actual lowering callers. -/
theorem gamma1_project_ne_closed_box (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    projectedPlane (gamma1 m j s)≠projectedPlane (boxPoint m p i u) := by
  intro he
  have hs01 : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  rw [gamma1_eq_actualConnection m j hs01] at he
  have hsp := actualConnection_project_box_lift m j p i (targetParameter_mem m j hs01) hu he
  exact gamma1_ne_boxPoint_interior m j p i hs hu ((gamma1_eq_actualConnection m j hs01).trans hsp)

/-- Paired actual full interior gates for the later lift and lower stages. -/
theorem paired_project_ne_closed_box (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    projectedPlane (gamma0 m j s)≠projectedPlane (boxPoint m p i u) ∧
      projectedPlane (gamma1 m j s)≠projectedPlane (boxPoint m p i u) :=
  ⟨gamma0_project_ne_closed_box m j p i hs hu,gamma1_project_ne_closed_box m j p i hs hu⟩
end KnotHolonomy.Family.TwoBoxConnectorJetData