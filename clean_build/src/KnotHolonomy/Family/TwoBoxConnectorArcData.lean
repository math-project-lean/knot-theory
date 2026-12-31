import KnotHolonomy.Family.TwoBoxRightBoxMotion
import KnotHolonomy.Family.TwoBoxSourceClock

/-!
# Actual closed connector data after the two-box motion

The maps are literal circle pullbacks. The target parameter is the actual
positive integrated source clock, not a prescribed affine interpolation.
No connector movie, new-family identification or separation certificate is
assumed by these definitions.
-/
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxConnectorArcData
open DoubleTwistLayout DoubleTwistCurve
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev R3 := SphereChart.R3

/-- Actual old real source clock on each connector, normalized only in source. -/
def oldClock (m : ℕ) (j : Fin 4) (s : ℝ) : ℝ :=
  TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j*s

theorem oldLength_pos (m : ℕ) (j : Fin 4) : 0<TwoBoxSourceClock.connectorLength m j := by
  linarith [TwoBoxSourceClock.connectorLength_ge_four m j]

theorem oldLength_lt_period (m : ℕ) (j : Fin 4) :
    TwoBoxSourceClock.connectorLength m j<period m := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [TwoBoxSourceClock.connectorLength,period] <;> linarith

theorem oldClock_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (oldClock m j) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem oldClock_hasDerivAt (m : ℕ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (oldClock m j) (TwoBoxSourceClock.connectorLength m j) s := by
  convert! (hasDerivAt_const s (TwoBoxSourceClock.connectorStart m j)).add
    ((hasDerivAt_id s).const_mul (TwoBoxSourceClock.connectorLength m j)) using 1
  simp
theorem oldClock_strictMono (m : ℕ) (j : Fin 4) : StrictMono (oldClock m j) := by
  intro s t h
  have hh := mul_lt_mul_of_pos_left h (oldLength_pos m j)
  dsimp [oldClock]
  linarith
@[simp] theorem oldClock_zero (m : ℕ) (j : Fin 4) :
    oldClock m j 0=TwoBoxSourceClock.connectorStart m j := by simp [oldClock]
@[simp] theorem oldClock_one (m : ℕ) (j : Fin 4) :
    oldClock m j 1=TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j := by
  simp [oldClock]

theorem oldClock_mem_connector (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    oldClock m j s∈Icc (TwoBoxSourceClock.connectorStart m j)
      (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j) := by
  constructor
  · simpa only [oldClock_zero] using (oldClock_strictMono m j).monotone hs.1
  · simpa only [oldClock_one] using (oldClock_strictMono m j).monotone hs.2

theorem connector_clock_bounds (m : ℕ) (j : Fin 4) :
    0<TwoBoxSourceClock.connectorStart m j ∧
      TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j≤period m := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,period] <;> constructor <;> linarith

theorem oldClock_mem_period (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    oldClock m j s∈Icc (0:ℝ) (period m) := by
  have h := oldClock_mem_connector m j hs
  exact ⟨(connector_clock_bounds m j).1.le.trans h.1,h.2.trans (connector_clock_bounds m j).2⟩

/-- Actual circle source map; its final top endpoint wraps without duplicating the arc source. -/
def sourcePoint (m : ℕ) (j : Fin 4) (s : ℝ) : Circle :=
  Circle.exp (2*Real.pi/period m*oldClock m j s)

theorem sourcePoint_injOn (m : ℕ) (j : Fin 4) : InjOn (sourcePoint m j) (Icc (0:ℝ) 1) := by
  intro s hs t ht h
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  have hP := period_pos m
  have hπ := Real.pi_pos
  have he : oldClock m j s=oldClock m j t+(n:ℝ)*period m := by
    calc oldClock m j s
      =period m/(2*Real.pi)*(2*Real.pi/period m*oldClock m j s) := by field_simp
      _=period m/(2*Real.pi)*(2*Real.pi/period m*oldClock m j t+(n:ℝ)*(2*Real.pi)) :=
        congrArg (fun r=>period m/(2*Real.pi)*r) hn
      _=oldClock m j t+(n:ℝ)*period m := by field_simp [hP.ne',hπ.ne']
  have ha := oldClock_mem_connector m j hs
  have hb := oldClock_mem_connector m j ht
  have hd := oldLength_lt_period m j
  have hlow : -(period m)<(n:ℝ)*period m := by linarith [ha.1,ha.2,hb.1,hb.2]
  have hupp : (n:ℝ)*period m<period m := by linarith [ha.1,ha.2,hb.1,hb.2]
  have hnl : (-1:ℝ)<(n:ℝ) := by nlinarith
  have hnu : (n:ℝ)<1 := by nlinarith
  have hni : (-1:ℤ)<n ∧ n<1 := by exact_mod_cast And.intro hnl hnu
  have hn0 : n=0 := by omega
  rw [hn0] at he
  simp only [Int.cast_zero,zero_mul,add_zero] at he
  exact (oldClock_strictMono m j).injective he

/-- Actual integrated target parameter on a connector. -/
def targetParameter (m : ℕ) (j : Fin 4) (s : ℝ) : ℝ :=
  TwoBoxSourceClock.clock m (oldClock m j s)-TwoBoxSourceClock.targetStart j

theorem targetParameter_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (targetParameter m j) :=
  ((TwoBoxSourceClock.clock_smooth m).comp (oldClock_smooth m j)).sub contDiff_const

theorem targetParameter_hasDerivAt (m : ℕ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (targetParameter m j)
      (TwoBoxSourceClock.density m (oldClock m j s)*TwoBoxSourceClock.connectorLength m j) s :=
  ((TwoBoxSourceClock.clock_hasDerivAt m _).comp s (oldClock_hasDerivAt m j s)).sub_const _

theorem targetParameter_deriv_pos (m : ℕ) (j : Fin 4) (s : ℝ) :
    0<deriv (targetParameter m j) s := by
  rw [(targetParameter_hasDerivAt m j s).deriv]
  exact mul_pos (TwoBoxSourceClock.density_pos m _) (oldLength_pos m j)

theorem targetParameter_strictMono (m : ℕ) (j : Fin 4) : StrictMono (targetParameter m j) := by
  intro s t h
  exact sub_lt_sub_right ((TwoBoxSourceClock.clock_strictMono m) (oldClock_strictMono m j h)) _

@[simp] theorem targetParameter_zero (m : ℕ) (j : Fin 4) : targetParameter m j 0=0 := by
  rw [targetParameter,oldClock_zero,TwoBoxSourceClock.clock_connectorStart,sub_self]
@[simp] theorem targetParameter_one (m : ℕ) (j : Fin 4) :
    targetParameter m j 1=TwoBoxSourceClock.targetLength j := by
  rw [targetParameter,oldClock_one,TwoBoxSourceClock.clock_connectorEnd]
  ring

theorem targetParameter_mem (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    targetParameter m j s∈Icc (0:ℝ) (TwoBoxSourceClock.targetLength j) := by
  exact ⟨by simpa using (targetParameter_strictMono m j).monotone hs.1,
    by simpa using (targetParameter_strictMono m j).monotone hs.2⟩

theorem targetLength_eq_connectionLength (j : Fin 4) :
    TwoBoxSourceClock.targetLength j=TwoBoxClosedCurve.connectionLength j := by
  fin_cases j <;> rfl

/-- Literal post-flow actual circle. -/
def postFlowCircle (m : ℕ) (z : Circle) : R3 := TwoBoxRightBoxMotion.twoBoxFamily m (1,z)
/-- Literal independent target circle, with the genuine positive source diffeomorphism. -/
def targetCircle (m : ℕ) (z : Circle) : R3 :=
  TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
    (TwoBoxSourceClock.sourceDiffeomorph m z)

def gamma0 (m : ℕ) (j : Fin 4) (s : ℝ) : R3 := postFlowCircle m (sourcePoint m j s)
def gamma1 (m : ℕ) (j : Fin 4) (s : ℝ) : R3 := targetCircle m (sourcePoint m j s)

theorem gamma0_eq_periodic (m : ℕ) (j : Fin 4) (s : ℝ) :
    gamma0 m j s=TwoBoxRightBoxMotion.twoBoxMotion m 1 (periodicCurve m (oldClock m j s)) := by
  unfold gamma0 postFlowCircle sourcePoint TwoBoxRightBoxMotion.twoBoxFamily circleCurve
  rw [PeriodicCircleCurve.descend_scaled_exp]

theorem gamma1_eq_periodic (m : ℕ) (j : Fin 4) (s : ℝ) :
    gamma1 m j s=TwoBoxClosedCurve.periodicCurve (IntegerTwistTangle.decreasingWord m)
      (IntegerTwistTangle.decreasingWord m) (TwoBoxSourceClock.clock m (oldClock m j s)) := by
  unfold gamma1 targetCircle sourcePoint
  rw [TwoBoxSourceClock.sourceDiffeomorph_scaled_exp]
  change (TwoBoxClosedCurve.data (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)).circleCurve
    (Circle.exp (2*Real.pi/28*TwoBoxSourceClock.clock m (oldClock m j s)))=_
  have h := (TwoBoxClosedCurve.data (IntegerTwistTangle.decreasingWord m)
    (IntegerTwistTangle.decreasingWord m)).circleCurve_scaled_exp (TwoBoxSourceClock.clock m (oldClock m j s))
  rw [TwoBoxClosedCurve.data_period_eq] at h
  exact h

theorem gamma0_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (gamma0 m j) := by
  rw [show gamma0 m j=(fun s=>TwoBoxRightBoxMotion.twoBoxMotion m 1 (periodicCurve m (oldClock m j s))) from
    funext (gamma0_eq_periodic m j)]
  exact (TwoBoxRightBoxMotion.twoBoxMotion m 1).contDiff.comp
    ((periodicCurve_smooth m).comp (oldClock_smooth m j))

theorem gamma1_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (gamma1 m j) := by
  rw [show gamma1 m j=(fun s=>TwoBoxClosedCurve.periodicCurve (IntegerTwistTangle.decreasingWord m)
      (IntegerTwistTangle.decreasingWord m) (TwoBoxSourceClock.clock m (oldClock m j s))) from
    funext (gamma1_eq_periodic m j)]
  exact (TwoBoxClosedCurve.periodicCurve_smooth _ _).comp
    ((TwoBoxSourceClock.clock_smooth m).comp (oldClock_smooth m j))

/-- All four twist corrections vanish on every complete closed connector interval. -/
theorem rawCurve_eq_baseline_connector (m : ℕ) (j : Fin 4) {t : ℝ}
    (ht : t∈Icc (TwoBoxSourceClock.connectorStart m j)
      (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j)) :
    rawCurve m t=baseline m t := by
  have hc : ∀b : Fin 4,correction m (boxLabel b) (boxParameter m b t)=0 := by
    intro b
    apply correction_zero_collar
    have hw := width_ge_two m
    have hb : t≤boxStart m b+1 ∨ boxStart m b+width m-1≤t := by
      fin_cases j <;> fin_cases b <;>
        norm_num [TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,boxStart] at ht ⊢ <;>
        first | (left;linarith) | (right;linarith)
    rcases hb with hb|hb
    · exact boxParameter_before m b t hb
    · exact boxParameter_after m b t hb
  simp [rawCurve,hc]

theorem baseline_height_zero (m : ℕ) (t : ℝ) : baseline m t 2=0 := by
  simp [baseline,Fin.sum_univ_succ,startPoint,runVelocity,velocityJump]

/-- Closed-period equality includes the actual closing seam endpoint. -/
theorem periodicCurve_eq_raw_closed (m : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (period m)) :
    periodicCurve m t=rawCurve m t := by
  by_cases h : t<period m
  · exact periodicCurve_eq_raw m t ⟨ht.1,h⟩
  · have he : t=period m := le_antisymm ht.2 (not_lt.mp h)
    subst t
    have hp := periodicCurve_periodic m 0
    rw [zero_add] at hp
    rw [hp,periodicCurve_eq_raw m 0 ⟨le_rfl,period_pos m⟩,
      rawCurve_left m 0 (by norm_num),rawCurve_right m (period m) (by linarith)]
    simp

theorem gamma0_eq_motion_baseline (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    gamma0 m j s=TwoBoxRightBoxMotion.twoBoxMotion m 1 (baseline m (oldClock m j s)) := by
  rw [gamma0_eq_periodic,periodicCurve_eq_raw_closed m (oldClock_mem_period m j hs),
    rawCurve_eq_baseline_connector m j (oldClock_mem_connector m j hs)]

theorem gamma1_eq_actualConnection (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    gamma1 m j s=TwoBoxClosedCurve.actualConnection j (targetParameter m j s) := by
  unfold gamma1 targetCircle sourcePoint
  rw [TwoBoxSourceClock.sourceDiffeomorph_scaled_exp]
  let i : Fin 8 := ⟨2*j.val+1,by omega⟩
  have hi : i.val%2≠0 := by dsimp [i];omega
  have hj : TwoBoxClosedCurve.pairIndex i=j := by
    apply Fin.ext
    dsimp [TwoBoxClosedCurve.pairIndex,i]
    omega
  have hh : targetParameter m j s∈Icc (0:ℝ) (TwoBoxClosedCurve.arcLength i) := by
    rw [TwoBoxClosedCurve.arcLength,ite_eq_right hi,hj]
    simpa only [←targetLength_eq_connectionLength] using targetParameter_mem m j hs
  have he : TwoBoxClosedCurve.arcOffset i=TwoBoxSourceClock.targetStart j := by
    fin_cases j <;> rfl
  have ht : TwoBoxSourceClock.targetStart j+targetParameter m j s=
      TwoBoxSourceClock.clock m (oldClock m j s) := by unfold targetParameter;ring
  have h := TwoBoxClosedCurve.circleCurve_scaled_exp_arc (IntegerTwistTangle.decreasingWord m)
    (IntegerTwistTangle.decreasingWord m) i hh
  rw [he,ht] at h
  simpa only [TwoBoxClosedCurve.prescribedArc,ite_eq_right hi,hj] using h
theorem actualConnection_height_zero (j : Fin 4) (s : ℝ) :
    TwoBoxClosedCurve.actualConnection j s 2=0 := by
  fin_cases j
  · simp [TwoBoxClosedCurve.actualConnection,TwoBoxTangleClosure.upperConnection]
  · simp [TwoBoxClosedCurve.actualConnection,TwoBoxTangleClosure.lowerConnection,
      TwoBoxTangleClosure.upperConnection]
  · exact TwoBoxNumeratorCaps.bottomCap_height_zero s
  · exact TwoBoxNumeratorCaps.topCap_height_zero s

theorem gamma0_height_zero (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : gamma0 m j s 2=0 := by
  rw [gamma0_eq_motion_baseline m j hs,TwoBoxRightBoxMotion.twoBoxMotion_z,baseline_height_zero]

theorem gamma1_height_zero (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : gamma1 m j s 2=0 := by
  rw [gamma1_eq_actualConnection m j hs,actualConnection_height_zero]

theorem gamma0_injOn (m : ℕ) (j : Fin 4) : InjOn (gamma0 m j) (Icc (0:ℝ) 1) := by
  intro s hs t ht he
  apply sourcePoint_injOn m j hs ht
  exact (TwoBoxRightBoxMotion.twoBoxFamily_embedding m 1).isEmbedding.injective he

theorem gamma1_injOn (m : ℕ) (j : Fin 4) : InjOn (gamma1 m j) (Icc (0:ℝ) 1) := by
  intro s hs t ht he
  apply sourcePoint_injOn m j hs ht
  apply (TwoBoxSourceClock.sourceDiffeomorph m).injective
  exact (TwoBoxClosedCurve.circleCurve_isSmoothEmbedding _ _).isEmbedding.injective he

/-- Explicit common endpoint dictionary in U,V,bottom,top order. -/
def initialPoint : Fin 4→R3 := ![![-2,1,0],![2,-1,0],![-4,-1,0],![4,1,0]]
def terminalPoint : Fin 4→R3 := ![![2,1,0],![-2,-1,0],![4,-1,0],![-4,1,0]]

@[simp] theorem actualConnection_zero (j : Fin 4) : TwoBoxClosedCurve.actualConnection j 0=initialPoint j := by
  fin_cases j <;> simp [TwoBoxClosedCurve.actualConnection,initialPoint]
@[simp] theorem actualConnection_end (j : Fin 4) :
    TwoBoxClosedCurve.actualConnection j (TwoBoxSourceClock.targetLength j)=terminalPoint j := by
  fin_cases j <;> simp [TwoBoxClosedCurve.actualConnection,TwoBoxSourceClock.targetLength,terminalPoint]

@[simp] theorem gamma1_zero (m : ℕ) (j : Fin 4) : gamma1 m j 0=initialPoint j := by
  rw [gamma1_eq_actualConnection m j (by norm_num),targetParameter_zero,actualConnection_zero]
@[simp] theorem gamma1_one (m : ℕ) (j : Fin 4) : gamma1 m j 1=terminalPoint j := by
  rw [gamma1_eq_actualConnection m j (by norm_num),targetParameter_one,actualConnection_end]

/-- Actual aligned circle values on every whole closed box, using the proved motion and clock. -/
theorem circles_eq_on_box (m : ℕ) (p i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    postFlowCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i s))=
      targetCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i s)) := by
  fin_cases p
  · change postFlowCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s))=targetCircle m _
    rw [postFlowCircle,TwoBoxRightBoxMotion.twoBoxFamily_K_box m i hs]
    exact TwoBoxSourceClock.leftAffine_oldCircle_sourceDiffeomorph m i hs
  · change postFlowCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s))=targetCircle m _
    rw [postFlowCircle,TwoBoxRightBoxMotion.twoBoxFamily_L_box m i hs]
    exact TwoBoxSourceClock.rightAffine_oldCircle_sourceDiffeomorph m i hs

/-- Actual positive circle-source parameterization proves all-real regularity of the old lift. -/
theorem oldPeriodic_regular (m : ℕ) (t : ℝ) : deriv (periodicCurve m) t≠0 := by
  rw [periodicCurve,PeriodicCircleCurve.periodize_deriv (period_pos m) (rawCurve_smooth m)
    radius_pos (rawCurve_seam m)]
  have h := toIcoMod_mem_Ico (period_pos m) 0 t
  exact DoubleTwistEmbedding.rawCurve_deriv_ne_zero m _ ⟨by simpa using h.1,by simpa using h.2.le⟩

private theorem native_fderiv_injective (f : R3≃ₘ[ℝ]R3) (p : R3) :
    Injective (fderiv ℝ f p) := by
  have hd := ((f.symm.contDiff.differentiable (by simp) (f p)).hasFDerivAt).comp p
    ((f.contDiff.differentiable (by simp) p).hasFDerivAt)
  have he : (f.symm : R3→R3) ∘ f=id := funext f.symm_apply_apply
  have hid : (fderiv ℝ f.symm (f p)).comp (fderiv ℝ f p)=ContinuousLinearMap.id ℝ R3 := by
    simpa [he] using hd.fderiv.symm
  intro a b hab
  have h := congrArg (fderiv ℝ f.symm (f p)) hab
  change ((fderiv ℝ f.symm (f p)).comp (fderiv ℝ f p)) a=
    ((fderiv ℝ f.symm (f p)).comp (fderiv ℝ f p)) b at h
  rw [hid] at h
  exact h

theorem gamma0_hasDerivAt (m : ℕ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (gamma0 m j)
      ((fderiv ℝ (TwoBoxRightBoxMotion.twoBoxMotion m 1) (periodicCurve m (oldClock m j s)))
        (TwoBoxSourceClock.connectorLength m j • deriv (periodicCurve m) (oldClock m j s))) s := by
  have hg := ((periodicCurve_smooth m).differentiable (by simp) (oldClock m j s)).hasDerivAt.scomp s
    (oldClock_hasDerivAt m j s)
  have hf := ((TwoBoxRightBoxMotion.twoBoxMotion m 1).contDiff.differentiable (by simp)
    (periodicCurve m (oldClock m j s))).hasFDerivAt.comp_hasDerivAt s hg
  simpa only [Function.comp_def,←gamma0_eq_periodic] using hf

theorem gamma0_regular (m : ℕ) (j : Fin 4) (s : ℝ) : deriv (gamma0 m j) s≠0 := by
  rw [(gamma0_hasDerivAt m j s).deriv]
  intro h
  have he : TwoBoxSourceClock.connectorLength m j • deriv (periodicCurve m) (oldClock m j s)=0 :=
    native_fderiv_injective _ _ (by simpa only [map_zero] using h)
  rcases smul_eq_zero.mp he with hd|hr
  · exact (oldLength_pos m j).ne' hd
  · exact oldPeriodic_regular m _ hr

theorem gamma1_hasDerivAt (m : ℕ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (gamma1 m j)
      ((TwoBoxSourceClock.density m (oldClock m j s)*TwoBoxSourceClock.connectorLength m j) •
        deriv (TwoBoxClosedCurve.periodicCurve (IntegerTwistTangle.decreasingWord m)
          (IntegerTwistTangle.decreasingWord m)) (TwoBoxSourceClock.clock m (oldClock m j s))) s := by
  have hc := (TwoBoxSourceClock.clock_hasDerivAt m (oldClock m j s)).comp s (oldClock_hasDerivAt m j s)
  have hp := ((TwoBoxClosedCurve.periodicCurve_smooth (IntegerTwistTangle.decreasingWord m)
    (IntegerTwistTangle.decreasingWord m)).differentiable (by simp)
      (TwoBoxSourceClock.clock m (oldClock m j s))).hasDerivAt.scomp s hc
  simpa only [Function.comp_def,←gamma1_eq_periodic] using hp

theorem gamma1_regular (m : ℕ) (j : Fin 4) (s : ℝ) : deriv (gamma1 m j) s≠0 := by
  rw [(gamma1_hasDerivAt m j s).deriv]
  intro h
  rcases smul_eq_zero.mp h with hc|hr
  · exact (mul_pos (TwoBoxSourceClock.density_pos m _) (oldLength_pos m j)).ne' hc
  · exact TwoBoxClosedCurve.periodicCurve_regular _ _ _ hr

/-- Literal box endpoint sources adjacent to each connector, in source traversal order. -/
def startBox : Fin 4→Fin 2×Fin 2 := ![(0,0),(1,0),(0,1),(1,1)]
def startBoxParameter : Fin 4→ℝ := ![1,0,0,1]
def endBox : Fin 4→Fin 2×Fin 2 := ![(1,0),(0,1),(1,1),(0,0)]
def endBoxParameter : Fin 4→ℝ := ![1,1,0,0]
def endPeriodCount : Fin 4→ℤ := ![0,0,0,1]

theorem startBoxParameter_mem (j : Fin 4) : startBoxParameter j∈Icc (0:ℝ) 1 := by
  fin_cases j <;> norm_num [startBoxParameter]
theorem endBoxParameter_mem (j : Fin 4) : endBoxParameter j∈Icc (0:ℝ) 1 := by
  fin_cases j <;> norm_num [endBoxParameter]

theorem connectorStart_eq_startBoxClock (m : ℕ) (j : Fin 4) :
    TwoBoxSourceClock.connectorStart m j=
      TwoBoxFamilyCoordinates.oldBoxClock m (startBox j).1 (startBox j).2 (startBoxParameter j) := by
  fin_cases j <;> norm_num [TwoBoxSourceClock.connectorStart,TwoBoxFamilyCoordinates.oldBoxClock,
    startBox,startBoxParameter,DoubleTwistCrossingIndex.physicalBoxTraversal,
    DoubleTwistCrossingIndex.traversalClock,NormalizedIntegerTangle.sourceClock,width] <;> ring

theorem connectorEnd_eq_endBoxClock (m : ℕ) (j : Fin 4) :
    TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j=
      TwoBoxFamilyCoordinates.oldBoxClock m (endBox j).1 (endBox j).2 (endBoxParameter j)+
        (endPeriodCount j:ℝ)*period m := by
  fin_cases j <;> norm_num [TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,
    TwoBoxFamilyCoordinates.oldBoxClock,endBox,endBoxParameter,endPeriodCount,
    DoubleTwistCrossingIndex.physicalBoxTraversal,DoubleTwistCrossingIndex.traversalClock,
    NormalizedIntegerTangle.sourceClock,period,width] <;> ring

theorem sourcePoint_start_box (m : ℕ) (j : Fin 4) :
    sourcePoint m j 0=Circle.exp (2*Real.pi/period m*
      TwoBoxFamilyCoordinates.oldBoxClock m (startBox j).1 (startBox j).2 (startBoxParameter j)) := by
  rw [sourcePoint,oldClock_zero,connectorStart_eq_startBoxClock]

theorem sourcePoint_end_box (m : ℕ) (j : Fin 4) :
    sourcePoint m j 1=Circle.exp (2*Real.pi/period m*
      TwoBoxFamilyCoordinates.oldBoxClock m (endBox j).1 (endBox j).2 (endBoxParameter j)) := by
  apply Circle.exp_eq_exp.mpr
  refine ⟨endPeriodCount j,?_⟩
  rw [oldClock_one,connectorEnd_eq_endBoxClock]
  field_simp [(period_pos m).ne']

@[simp] theorem gamma0_zero (m : ℕ) (j : Fin 4) : gamma0 m j 0=initialPoint j := by
  have h := circles_eq_on_box m (startBox j).1 (startBox j).2 (startBoxParameter_mem j)
  rw [←sourcePoint_start_box] at h
  exact h.trans (gamma1_zero m j)

@[simp] theorem gamma0_one (m : ℕ) (j : Fin 4) : gamma0 m j 1=terminalPoint j := by
  have h := circles_eq_on_box m (endBox j).1 (endBox j).2 (endBoxParameter_mem j)
  rw [←sourcePoint_end_box] at h
  exact h.trans (gamma1_one m j)

/-- Literal closed connector images, with no image equality field assumed. -/
theorem gamma1_closed_image (m : ℕ) (j : Fin 4) :
    gamma1 m j '' Icc (0:ℝ) 1=TwoBoxClosedCurve.actualConnection j ''
      (targetParameter m j '' Icc (0:ℝ) 1) := by
  rw [←Set.image_comp]
  exact Set.image_congr (fun s hs=>gamma1_eq_actualConnection m j hs)

/-- Exact old V connector coordinates; this genuine whole interval is a straight ground run. -/
theorem old_V_baseline (m : ℕ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    baseline m (oldClock m 1 s)=![width m+4-4*s,-1,0] := by
  have ht : oldClock m 1 s∈DoubleTwistIntervals.runInterval m 2 := by
    have hw := width_ge_two m
    norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,DoubleTwistIntervals.runEnd,
      DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,cornerTime,radius,
      oldClock,TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength]
    constructor <;> linarith [hs.1,hs.2]
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m 2 _ ht]
  ext k
  fin_cases k
  · simp [DoubleTwistPieceData.runAffine,oldClock,TwoBoxSourceClock.connectorStart,
      TwoBoxSourceClock.connectorLength,period]
    ring
  · simp [DoubleTwistPieceData.runAffine]
  · simp [DoubleTwistPieceData.runAffine]
/-- Actual inverse target parameter, obtained from the frozen genuine real clock inverse. -/
def inverseTargetParameter (m : ℕ) (j : Fin 4) (u : ℝ) : ℝ :=
  ((TwoBoxSourceClock.realClockDiffeomorph m).symm (TwoBoxSourceClock.targetStart j+u)-
    TwoBoxSourceClock.connectorStart m j)/TwoBoxSourceClock.connectorLength m j

theorem targetParameter_inverse (m : ℕ) (j : Fin 4) (u : ℝ) :
    targetParameter m j (inverseTargetParameter m j u)=u := by
  have hc : oldClock m j (inverseTargetParameter m j u)=
      (TwoBoxSourceClock.realClockDiffeomorph m).symm (TwoBoxSourceClock.targetStart j+u) := by
    unfold oldClock inverseTargetParameter
    field_simp [(oldLength_pos m j).ne']
    ring
  rw [targetParameter,hc,←TwoBoxSourceClock.realClockDiffeomorph_apply,
    Diffeomorph.apply_symm_apply]
  ring

theorem inverseTargetParameter_mem (m : ℕ) (j : Fin 4) {u : ℝ}
    (hu : u∈Icc (0:ℝ) (TwoBoxSourceClock.targetLength j)) :
    inverseTargetParameter m j u∈Icc (0:ℝ) 1 := by
  constructor
  · by_contra h
    have hh := targetParameter_strictMono m j (lt_of_not_ge h)
    rw [targetParameter_inverse,targetParameter_zero] at hh
    linarith [hu.1]
  · by_contra h
    have hh := targetParameter_strictMono m j (lt_of_not_ge h)
    rw [targetParameter_inverse,targetParameter_one] at hh
    linarith [hu.2]

theorem targetParameter_image_Icc (m : ℕ) (j : Fin 4) :
    targetParameter m j '' Icc (0:ℝ) 1=Icc (0:ℝ) (TwoBoxSourceClock.targetLength j) := by
  apply Subset.antisymm
  · rintro u ⟨s,hs,rfl⟩
    exact targetParameter_mem m j hs
  · intro u hu
    exact ⟨inverseTargetParameter m j u,inverseTargetParameter_mem m j hu,targetParameter_inverse m j u⟩

/-- Actual complete target connector image, not merely a subset or endpoint match. -/
theorem gamma1_full_closed_image (m : ℕ) (j : Fin 4) :
    gamma1 m j '' Icc (0:ℝ) 1=TwoBoxClosedCurve.actualConnection j ''
      Icc (0:ℝ) (TwoBoxSourceClock.targetLength j) := by
  rw [gamma1_closed_image,targetParameter_image_Icc]

abbrev Plane := Fin 2→ℝ
/-- Literal first-two-coordinate projection of shared R3. -/
def projectedPlane (p : R3) : Plane := fun i=>p i.castSucc

private theorem project_eq_of_ground {p q : R3} (hp : p 2=0) (hq : q 2=0)
    (h : projectedPlane p=projectedPlane q) : p=q := by
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact hp.trans hq.symm

private theorem ground_deriv_height (f : ℝ→R3) (hf : ContDiff ℝ ∞ f)
    (hground : ∀s∈Icc (0:ℝ) 1,f s 2=0) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : deriv f s 2=0 := by
  let flat : ℝ→R3 := fun r=>![f r 0,f r 1,0]
  have hflat : ContDiff ℝ ∞ flat := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_pi.mp hf 0
    · exact contDiff_pi.mp hf 1
    · exact contDiff_const
  have he : EqOn f flat (Icc (0:ℝ) 1) := by
    intro r hr
    ext i
    fin_cases i <;> simp [flat,hground r hr]
  have hd := DoubleTwistEmbedding.deriv_eq_of_eqOn_Icc (by norm_num : (0:ℝ)<1) hf hflat he hs
  have hz := hasDerivAt_pi.mp ((hflat.differentiable (by simp) s).hasDerivAt) (2:Fin 3)
  change HasDerivAt (fun _ : ℝ=> (0:ℝ)) (deriv flat s 2) s at hz
  exact (congrFun hd 2).trans (hz.unique (hasDerivAt_const s 0))

private theorem projected_deriv (f : ℝ→R3) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun r=>projectedPlane (f r)) s=projectedPlane (deriv f s) := by
  have h := (hf.differentiable (by simp) s).hasDerivAt
  exact (hasDerivAt_pi.mpr fun i : Fin 2=>hasDerivAt_pi.mp h i.castSucc).deriv

private theorem projected_regular (f : ℝ→R3) (hf : ContDiff ℝ ∞ f) {s : ℝ}
    (hreg : deriv f s≠0) (hground : ∀r∈Icc (0:ℝ) 1,f r 2=0)
    (hs : s∈Icc (0:ℝ) 1) : deriv (fun r=>projectedPlane (f r)) s≠0 := by
  rw [projected_deriv f hf]
  intro hz
  apply hreg
  ext i
  fin_cases i
  · exact congrFun hz 0
  · exact congrFun hz 1
  · exact ground_deriv_height f hf hground hs

theorem gamma0_projected_regular (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    deriv (fun r=>projectedPlane (gamma0 m j r)) s≠0 :=
  projected_regular (gamma0 m j) (gamma0_smooth m j) (gamma0_regular m j s)
    (fun _ hr=>gamma0_height_zero m j hr) hs

theorem gamma1_projected_regular (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    deriv (fun r=>projectedPlane (gamma1 m j r)) s≠0 :=
  projected_regular (gamma1 m j) (gamma1_smooth m j) (gamma1_regular m j s)
    (fun _ hr=>gamma1_height_zero m j hr) hs

theorem gamma0_projected_injOn (m : ℕ) (j : Fin 4) :
    InjOn (fun s=>projectedPlane (gamma0 m j s)) (Icc (0:ℝ) 1) := by
  intro s hs t ht he
  exact gamma0_injOn m j hs ht (project_eq_of_ground
    (gamma0_height_zero m j hs) (gamma0_height_zero m j ht) he)

theorem gamma1_projected_injOn (m : ℕ) (j : Fin 4) :
    InjOn (fun s=>projectedPlane (gamma1 m j s)) (Icc (0:ℝ) 1) := by
  intro s hs t ht he
  exact gamma1_injOn m j hs ht (project_eq_of_ground
    (gamma1_height_zero m j hs) (gamma1_height_zero m j ht) he)
private theorem positive_affine_mem_Icc {a b lo hi x : ℝ} (ha : 0<a) :
    a*x+b∈Icc (a*lo+b) (a*hi+b) ↔ x∈Icc lo hi := by
  constructor
  · intro h
    constructor
    · by_contra hx
      have hm := mul_lt_mul_of_pos_left (not_le.mp hx) ha
      linarith [h.1]
    · by_contra hx
      have hm := mul_lt_mul_of_pos_left (not_le.mp hx) ha
      linarith [h.2]
  · intro h
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h.1 ha.le],
      by linarith [mul_le_mul_of_nonneg_left h.2 ha.le]⟩
/-- Exact rectangle that is the final image of the actual old K fat box. -/
def leftImageFat (m : ℕ) : Set R3 := {p | p 0∈Icc
    ((2/width m)*(-1/4)-4) ((2/width m)*(width m+1/4)-4) ∧
      p 1∈Icc (-5/4:ℝ) (5/4) ∧ p 2∈Icc (-5/4:ℝ) (5/4)}

/-- Exact rectangle that is the final image of the actual old L fat box. -/
def rightImageFat (m : ℕ) : Set R3 := {p | p 0∈Icc (7/4:ℝ) (17/4) ∧
    p 1∈Icc ((2/width m)*(width m+15/4)-(2/width m)*(width m+4)-1)
      ((2/width m)*(2*width m+17/4)-(2/width m)*(width m+4)-1) ∧
        p 2∈Icc (-5/4:ℝ) (5/4)}

theorem leftImageFat_coordinates (m : ℕ) (p : R3) : p∈leftImageFat m ↔
    p 0∈Icc (-4-1/(2*width m)) (-2+1/(2*width m)) ∧
      p 1∈Icc (-5/4:ℝ) (5/4) ∧ p 2∈Icc (-5/4:ℝ) (5/4) := by
  have hlo : (2/width m)*(-1/4)-4=-4-1/(2*width m) := by
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  have hhi : (2/width m)*(width m+1/4)-4=-2+1/(2*width m) := by
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  change p 0∈Icc _ _ ∧ _ ↔ _
  rw [hlo,hhi]

theorem rightImageFat_coordinates (m : ℕ) (p : R3) : p∈rightImageFat m ↔
    p 0∈Icc (7/4:ℝ) (17/4) ∧ p 1∈Icc (-1-1/(2*width m)) (1+1/(2*width m)) ∧
      p 2∈Icc (-5/4:ℝ) (5/4) := by
  have hlo : (2/width m)*(width m+15/4)-(2/width m)*(width m+4)-1=-1-1/(2*width m) := by
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  have hhi : (2/width m)*(2*width m+17/4)-(2/width m)*(width m+4)-1=1+1/(2*width m) := by
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  change p 0∈Icc _ _ ∧ p 1∈Icc _ _ ∧ _ ↔ _
  rw [hlo,hhi]

theorem leftAffine_mem_imageFat_iff (m : ℕ) (p : R3) :
    TwoBoxFamilyCoordinates.leftAffine m p∈leftImageFat m ↔ p∈TwoBoxLeftBoxMotion.leftFatBox m := by
  have ha : 0<2/width m := div_pos (by norm_num) (TwoBoxFamilyCoordinates.width_positive m)
  have hx : -4+2*p 0/width m=(2/width m)*p 0-4 := by ring
  rw [TwoBoxFamilyCoordinates.leftAffine_apply]
  change (-4+2*p 0/width m)∈Icc _ _ ∧ p 1∈Icc _ _ ∧ p 2∈Icc _ _ ↔ _
  rw [hx]
  exact and_congr (positive_affine_mem_Icc (b:=(-4:ℝ)) ha) Iff.rfl

theorem rightAffine_mem_imageFat_iff (m : ℕ) (p : R3) :
    TwoBoxFamilyCoordinates.rightAffine m p∈rightImageFat m ↔ p∈TwoBoxRightBoxMotion.shrinkBox m := by
  rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox,TwoBoxFamilyCoordinates.rightAffine_apply]
  have ha : 0<2/width m := div_pos (by norm_num) (TwoBoxFamilyCoordinates.width_positive m)
  have hy : 2*(p 0-width m-4)/width m-1=
      (2/width m)*p 0+(-(2/width m)*(width m+4)-1) := by ring
  have hx : (1-p 1∈Icc (7/4:ℝ) (17/4)) ↔ p 1∈Icc (-13/4:ℝ) (-3/4) := by
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  change (1-p 1∈Icc _ _) ∧ (2*(p 0-width m-4)/width m-1∈Icc _ _) ∧
    (p 2∈Icc _ _) ↔ _
  rw [hy,hx]
  have hp := positive_affine_mem_Icc (b:=(-(2/width m)*(width m+4)-1))
    (lo:=width m+15/4) (hi:=2*width m+17/4) (x:=p 0) ha
  have hlo : (2/width m)*(width m+15/4)+(-(2/width m)*(width m+4)-1)=
      (2/width m)*(width m+15/4)-(2/width m)*(width m+4)-1 := by ring
  have hhi : (2/width m)*(2*width m+17/4)+(-(2/width m)*(width m+4)-1)=
      (2/width m)*(2*width m+17/4)-(2/width m)*(width m+4)-1 := by ring
  rw [hlo,hhi] at hp
  rw [hp]
  exact and_left_comm

theorem leftAffine_fat_image (m : ℕ) :
    TwoBoxFamilyCoordinates.leftAffine m '' TwoBoxLeftBoxMotion.leftFatBox m=leftImageFat m := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (leftAffine_mem_imageFat_iff m q).2 hq
  · intro hp
    refine ⟨(TwoBoxFamilyCoordinates.leftAffine m).symm p,?_,AffineEquiv.apply_symm_apply _ _⟩
    apply (leftAffine_mem_imageFat_iff m _).1
    simpa only [AffineEquiv.apply_symm_apply] using hp

theorem rightAffine_fat_image (m : ℕ) :
    TwoBoxFamilyCoordinates.rightAffine m '' TwoBoxRightBoxMotion.shrinkBox m=rightImageFat m := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (rightAffine_mem_imageFat_iff m q).2 hq
  · intro hp
    refine ⟨(TwoBoxFamilyCoordinates.rightAffine m).symm p,?_,AffineEquiv.apply_symm_apply _ _⟩
    apply (rightAffine_mem_imageFat_iff m _).1
    simpa only [AffineEquiv.apply_symm_apply] using hp

/-- The actual native motion sends the entire actual K fat box onto its explicit rectangle. -/
theorem motion_leftFat_image (m : ℕ) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 '' TwoBoxLeftBoxMotion.leftFatBox m=leftImageFat m := by
  rw [←leftAffine_fat_image]
  exact Set.image_congr (fun p hp=>TwoBoxRightBoxMotion.twoBoxMotion_K_fatBox_final m hp)

/-- The actual native motion sends the entire actual L fat box onto its explicit rectangle. -/
theorem motion_rightFat_image (m : ℕ) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 '' TwoBoxRightBoxMotion.shrinkBox m=rightImageFat m := by
  rw [←rightAffine_fat_image]
  exact Set.image_congr (fun p hp=>TwoBoxRightBoxMotion.twoBoxMotion_L_fatBox_final m hp)

theorem motion_mem_leftImageFat_iff (m : ℕ) (p : R3) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 p∈leftImageFat m ↔ p∈TwoBoxLeftBoxMotion.leftFatBox m := by
  rw [←motion_leftFat_image]
  constructor
  · rintro ⟨q,hq,he⟩
    exact (TwoBoxRightBoxMotion.twoBoxMotion m 1).injective he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem motion_mem_rightImageFat_iff (m : ℕ) (p : R3) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 p∈rightImageFat m ↔ p∈TwoBoxRightBoxMotion.shrinkBox m := by
  rw [←motion_rightFat_image]
  constructor
  · rintro ⟨q,hq,he⟩
    exact (TwoBoxRightBoxMotion.twoBoxMotion m 1).injective he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem gamma0_outside_leftImageFat_iff (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    gamma0 m j s∉leftImageFat m ↔ baseline m (oldClock m j s)∉TwoBoxLeftBoxMotion.leftFatBox m := by
  rw [gamma0_eq_motion_baseline m j hs]
  exact not_congr (motion_mem_leftImageFat_iff m _)

theorem gamma0_outside_rightImageFat_iff (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    gamma0 m j s∉rightImageFat m ↔ baseline m (oldClock m j s)∉TwoBoxRightBoxMotion.shrinkBox m := by
  rw [gamma0_eq_motion_baseline m j hs]
  exact not_congr (motion_mem_rightImageFat_iff m _)

/-- Actual trimmed V lies outside both old fat boxes, without an ordering assumption on plane maps. -/
theorem old_V_trimmed_outside_fat (m : ℕ) {s : ℝ} (hs : s∈Ioo (1/16:ℝ) (15/16)) :
    baseline m (oldClock m 1 s)∉TwoBoxLeftBoxMotion.leftFatBox m ∧
      baseline m (oldClock m 1 s)∉TwoBoxRightBoxMotion.shrinkBox m := by
  have hs01 : s∈Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [old_V_baseline m hs01]
  constructor
  · intro h
    have hx := h.1.2
    change width m+4-4*s≤width m+1/4 at hx
    linarith [hs.2]
  · intro h
    have hx := h.1 0
    change width m+15/4≤width m+4-4*s at hx
    linarith [hs.1]

theorem gamma0_V_trimmed_outside_images (m : ℕ) {s : ℝ} (hs : s∈Ioo (1/16:ℝ) (15/16)) :
    gamma0 m 1 s∉leftImageFat m ∧ gamma0 m 1 s∉rightImageFat m := by
  have hs01 : s∈Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [gamma0_outside_leftImageFat_iff m 1 hs01,gamma0_outside_rightImageFat_iff m 1 hs01]
  exact old_V_trimmed_outside_fat m hs
/-- The actual positive old clock is injective on (0,P], including the wrap point once. -/
private theorem oldExp_injOn_Ioc (m : ℕ) :
    InjOn (fun t : ℝ=>Circle.exp (2*Real.pi/period m*t)) (Ioc (0:ℝ) (period m)) := by
  intro a ha b hb heq
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp heq
  have hP := period_pos m
  have hπ := Real.pi_pos
  have he : a=b+(n:ℝ)*period m := by
    calc a=period m/(2*Real.pi)*(2*Real.pi/period m*a) := by field_simp [hP.ne',hπ.ne']
      _=period m/(2*Real.pi)*(2*Real.pi/period m*b+(n:ℝ)*(2*Real.pi)) :=
        congrArg (fun r=>period m/(2*Real.pi)*r) hn
      _=b+(n:ℝ)*period m := by field_simp [hP.ne',hπ.ne']
  have hlow : -(period m)<(n:ℝ)*period m := by linarith [ha.1,hb.2]
  have hupp : (n:ℝ)*period m<period m := by linarith [ha.2,hb.1]
  have hnl : (-1:ℝ)<(n:ℝ) := by nlinarith
  have hnu : (n:ℝ)<1 := by nlinarith
  have hni : (-1:ℤ)<n ∧ n<1 := by exact_mod_cast And.intro hnl hnu
  have hn0 : n=0 := by omega
  simpa only [hn0,Int.cast_zero,zero_mul,add_zero] using he

theorem connectorStart_gap (m : ℕ) (j k : Fin 4) (hjk : j<k) :
    TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j+width m≤
      TwoBoxSourceClock.connectorStart m k := by
  have hw := width_ge_two m
  change j.val<k.val at hjk
  fin_cases j
  all_goals fin_cases k
  all_goals dsimp only at hjk ⊢
  all_goals try norm_num [TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength] at hjk ⊢
  all_goals linarith

theorem sourcePoint_union_injective (m : ℕ) (j k : Fin 4) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) (he : sourcePoint m j s=sourcePoint m k t) :
    j=k ∧ s=t := by
  have ha := oldClock_mem_connector m j hs
  have hb := oldClock_mem_connector m k ht
  have heclock : oldClock m j s=oldClock m k t := oldExp_injOn_Ioc m
    ⟨lt_of_lt_of_le (connector_clock_bounds m j).1 ha.1,ha.2.trans (connector_clock_bounds m j).2⟩
    ⟨lt_of_lt_of_le (connector_clock_bounds m k).1 hb.1,hb.2.trans (connector_clock_bounds m k).2⟩ he
  have hjk : j=k := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hg := connectorStart_gap m j k h
      linarith [width_ge_two m,ha.2,hb.1]
    · have hg := connectorStart_gap m k j h
      linarith [width_ge_two m,hb.2,ha.1]
  subst k
  exact ⟨rfl,(oldClock_strictMono m j).injective heclock⟩

theorem postFlowCircle_injective (m : ℕ) : Injective (postFlowCircle m) :=
  (TwoBoxRightBoxMotion.twoBoxFamily_embedding m 1).isEmbedding.injective

theorem targetCircle_injective (m : ℕ) : Injective (targetCircle m) := by
  intro z w h
  exact (TwoBoxSourceClock.sourceDiffeomorph m).injective
    ((TwoBoxClosedCurve.circleCurve_isSmoothEmbedding _ _).isEmbedding.injective h)

theorem gamma0_union_injective (m : ℕ) (j k : Fin 4) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) (he : gamma0 m j s=gamma0 m k t) : j=k ∧ s=t :=
  sourcePoint_union_injective m j k hs ht (postFlowCircle_injective m he)

theorem gamma1_union_injective (m : ℕ) (j k : Fin 4) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) (he : gamma1 m j s=gamma1 m k t) : j=k ∧ s=t :=
  sourcePoint_union_injective m j k hs ht (targetCircle_injective m he)

theorem gamma0_ne_other_connector (m : ℕ) (j k : Fin 4) (hjk : j≠k) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : gamma0 m j s≠gamma0 m k t :=
  fun he=>hjk (gamma0_union_injective m j k hs ht he).1

theorem gamma1_ne_other_connector (m : ℕ) (j k : Fin 4) (hjk : j≠k) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : gamma1 m j s≠gamma1 m k t :=
  fun he=>hjk (gamma1_union_injective m j k hs ht he).1

theorem gamma0_projected_ne_other_connector (m : ℕ) (j k : Fin 4) (hjk : j≠k) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    projectedPlane (gamma0 m j s)≠projectedPlane (gamma0 m k t) :=
  fun he=>gamma0_ne_other_connector m j k hjk hs ht (project_eq_of_ground
    (gamma0_height_zero m j hs) (gamma0_height_zero m k ht) he)

theorem gamma1_projected_ne_other_connector (m : ℕ) (j k : Fin 4) (hjk : j≠k) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    projectedPlane (gamma1 m j s)≠projectedPlane (gamma1 m k t) :=
  fun he=>gamma1_ne_other_connector m j k hjk hs ht (project_eq_of_ground
    (gamma1_height_zero m j hs) (gamma1_height_zero m k ht) he)

theorem connector_box_clock_separation (m : ℕ) (j b : Fin 4) :
    boxStart m b+width m≤TwoBoxSourceClock.connectorStart m j ∨
      TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j≤boxStart m b := by
  have hw := width_ge_two m
  fin_cases j <;> fin_cases b <;> norm_num [boxStart,TwoBoxSourceClock.connectorStart,
    TwoBoxSourceClock.connectorLength] <;> first | (left;linarith) | (right;linarith)

theorem oldBoxClock_mem_Ico (m : ℕ) (p i : Fin 2) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    TwoBoxFamilyCoordinates.oldBoxClock m p i u∈Ico (0:ℝ) (period m) := by
  have h := TwoBoxFamilyCoordinates.oldBoxClock_mem_box m p i hu
  have hs := DoubleTwistCurve.boxStart_nonneg m (DoubleTwistCrossingIndex.physicalBoxTraversal p i)
  have he : boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal p i)+width m<period m := by
    generalize DoubleTwistCrossingIndex.physicalBoxTraversal p i=b
    fin_cases b <;> norm_num [boxStart,period] <;> linarith [width_ge_two m]
  exact ⟨hs.trans h.1,lt_of_le_of_lt h.2 he⟩

theorem sourcePoint_ne_box_interior (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    sourcePoint m j s≠Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u) := by
  intro he
  have ha0 : TwoBoxSourceClock.connectorStart m j<oldClock m j s := by
    simpa only [oldClock_zero] using oldClock_strictMono m j hs.1
  have ha1 : oldClock m j s<TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j := by
    simpa only [oldClock_one] using oldClock_strictMono m j hs.2
  have hc : oldClock m j s∈Ico (0:ℝ) (period m) :=
    ⟨(lt_trans (connector_clock_bounds m j).1 ha0).le,
      lt_of_lt_of_le ha1 (connector_clock_bounds m j).2⟩
  have hb := oldBoxClock_mem_Ico m p i hu
  have h := DoubleTwistProjectionRegular.scaled_exp_injOn_Ico m hc hb he
  have hbox := TwoBoxFamilyCoordinates.oldBoxClock_mem_box m p i hu
  rcases connector_box_clock_separation m j (DoubleTwistCrossingIndex.physicalBoxTraversal p i) with hd|hd
  · linarith [hbox.2]
  · linarith [hbox.1]

theorem gamma0_ne_postBox_interior (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    gamma0 m j s≠postFlowCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u)) :=
  fun h=>sourcePoint_ne_box_interior m j p i hs hu (postFlowCircle_injective m h)

theorem gamma1_ne_targetBox_interior (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    gamma1 m j s≠targetCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u)) :=
  fun h=>sourcePoint_ne_box_interior m j p i hs hu (targetCircle_injective m h)

theorem gamma0_ne_independentBox_interior (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    gamma0 m j s≠TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m)
      (IntegerTwistTangle.decreasingWord m) (Circle.exp (2*Real.pi/28*TwoBoxFamilyCoordinates.newBoxClock p i u)) := by
  have hb : postFlowCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u))=
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
        (Circle.exp (2*Real.pi/28*TwoBoxFamilyCoordinates.newBoxClock p i u)) := by
    rw [circles_eq_on_box m p i hu]
    unfold targetCircle
    rw [TwoBoxSourceClock.sourceDiffeomorph_oldBoxClock m p i hu]
  rw [←hb]
  exact gamma0_ne_postBox_interior m j p i hs hu

theorem gamma0_eq_postBox_imp_boundary (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (he : gamma0 m j s=postFlowCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u))) :
    s=0 ∨ s=1 := by
  by_contra h
  push Not at h
  exact gamma0_ne_postBox_interior m j p i
    ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1),lt_of_le_of_ne hs.2 h.2⟩ hu he

theorem gamma1_eq_targetBox_imp_boundary (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (he : gamma1 m j s=targetCircle m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m p i u))) :
    s=0 ∨ s=1 := by
  by_contra h
  push Not at h
  exact gamma1_ne_targetBox_interior m j p i
    ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1),lt_of_le_of_ne hs.2 h.2⟩ hu he
/-- The actual original collar coordinates, in U,V,bottom,top traversal order. -/
def oldStartCollarPoint (m : ℕ) (j : Fin 4) (r : ℝ) : R3 :=
  ![![width m+r,1,0],![width m+4-r,-1,0],![-r,-1,0],![2*width m+4+r,-3,0]] j
def oldEndCollarPoint (m : ℕ) (j : Fin 4) (r : ℝ) : R3 :=
  ![![2*width m+4+r,-1,0],![width m+r,-1,0],![width m+4-r,-3,0],![-r,1,0]] j

def startRun : Fin 4→Fin 9 := ![0,2,2,4]
def endRun : Fin 4→Fin 9 := ![2,2,4,8]

theorem start_collar_clock_mem_run (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    TwoBoxSourceClock.connectorStart m j+r∈DoubleTwistIntervals.runInterval m (startRun j) := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
    DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,
    cornerTime,radius,startRun,TwoBoxSourceClock.connectorStart,period] <;>
    constructor <;> linarith [hr.1,hr.2]

theorem end_collar_clock_mem_run (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-r∈
      DoubleTwistIntervals.runInterval m (endRun j) := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
    DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,
    cornerTime,radius,endRun,TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,period] <;>
    constructor <;> linarith [hr.1,hr.2]

theorem baseline_start_collar (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    baseline m (TwoBoxSourceClock.connectorStart m j+r)=oldStartCollarPoint m j r := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m (startRun j) _ (start_collar_clock_mem_run m j hr)]
  fin_cases j <;> ext i <;> fin_cases i <;> norm_num [DoubleTwistPieceData.runAffine,
    startRun,TwoBoxSourceClock.connectorStart,oldStartCollarPoint] <;> ring

theorem baseline_end_collar (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    baseline m (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-r)=oldEndCollarPoint m j r := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m (endRun j) _ (end_collar_clock_mem_run m j hr)]
  fin_cases j <;> ext i <;> fin_cases i <;> norm_num [DoubleTwistPieceData.runAffine,
    endRun,TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength,oldEndCollarPoint,period] <;> ring

/-- Literal endpoint-directed post-flow collars, rather than a germ equality with the target. -/
def newStartCollarPoint (m : ℕ) (j : Fin 4) (r : ℝ) : R3 :=
  ![![-2+2*r/width m,1,0],![2,-1-2*r/width m,0],![-4-2*r/width m,-1,0],![4,1+2*r/width m,0]] j
def newEndCollarPoint (m : ℕ) (j : Fin 4) (r : ℝ) : R3 :=
  ![![2,1+2*r/width m,0],![-2+2*r/width m,-1,0],![4,-1-2*r/width m,0],![-4-2*r/width m,1,0]] j

private theorem oldStartCollar_motion (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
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

private theorem oldEndCollar_motion (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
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

theorem start_collar_source_mem (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    r/TwoBoxSourceClock.connectorLength m j∈Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg hr.1 (oldLength_pos m j).le,
    (div_le_one₀ (oldLength_pos m j)).2 (by linarith [hr.2,TwoBoxSourceClock.connectorLength_ge_four m j])⟩

theorem end_collar_source_mem (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    1-r/TwoBoxSourceClock.connectorLength m j∈Icc (0:ℝ) 1 := by
  have h := start_collar_source_mem m j hr
  constructor <;> linarith [h.1,h.2]

theorem gamma0_start_collar (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    gamma0 m j (r/TwoBoxSourceClock.connectorLength m j)=newStartCollarPoint m j r := by
  have hc : oldClock m j (r/TwoBoxSourceClock.connectorLength m j)=TwoBoxSourceClock.connectorStart m j+r := by
    unfold oldClock
    field_simp [(oldLength_pos m j).ne']
  rw [gamma0_eq_motion_baseline m j (start_collar_source_mem m j hr),hc,
    baseline_start_collar m j hr,oldStartCollar_motion m j hr]

theorem gamma0_end_collar (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    gamma0 m j (1-r/TwoBoxSourceClock.connectorLength m j)=newEndCollarPoint m j r := by
  have hc : oldClock m j (1-r/TwoBoxSourceClock.connectorLength m j)=
      TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-r := by
    unfold oldClock
    field_simp [(oldLength_pos m j).ne']
    ring
  rw [gamma0_eq_motion_baseline m j (end_collar_source_mem m j hr),hc,
    baseline_end_collar m j hr,oldEndCollar_motion m j hr]

/-- Physical directed outward distances from the adjacent normalized core boxes. -/
def outwardDistance (j : Fin 4) (e : Fin 2) (p : R3) : ℝ :=
  ![![p 0+2,p 1-1],![-p 1-1,p 0+2],![-p 0-4,-p 1-1],![p 1-1,-p 0-4]] j e

theorem gamma0_start_outwardDistance (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    outwardDistance j 0 (gamma0 m j (r/TwoBoxSourceClock.connectorLength m j))=2*r/width m := by
  rw [gamma0_start_collar m j hr]
  fin_cases j <;> simp [outwardDistance,newStartCollarPoint]

theorem gamma0_end_outwardDistance (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Icc (0:ℝ) (1/8)) :
    outwardDistance j 1 (gamma0 m j (1-r/TwoBoxSourceClock.connectorLength m j))=2*r/width m := by
  rw [gamma0_end_collar m j hr]
  fin_cases j <;> simp [outwardDistance,newEndCollarPoint]

theorem gamma0_start_outward (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/8)) :
    0<outwardDistance j 0 (gamma0 m j (r/TwoBoxSourceClock.connectorLength m j)) := by
  rw [gamma0_start_outwardDistance m j ⟨hr.1.le,hr.2⟩]
  exact div_pos (mul_pos (by norm_num) hr.1) (TwoBoxFamilyCoordinates.width_positive m)

theorem gamma0_end_outward (m : ℕ) (j : Fin 4) {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/8)) :
    0<outwardDistance j 1 (gamma0 m j (1-r/TwoBoxSourceClock.connectorLength m j)) := by
  rw [gamma0_end_outwardDistance m j ⟨hr.1.le,hr.2⟩]
  exact div_pos (mul_pos (by norm_num) hr.1) (TwoBoxFamilyCoordinates.width_positive m)
/-- The literal scalar cutoff of the frozen translation field. -/
def translationCutoff (m : ℕ) (p : R3) : ℝ :=
  TwoBoxLeftBoxMotion.intervalCutoff (7/4) (TwoBoxRightBoxMotion.oldCenterX m+5/4) (p 0)*
    TwoBoxLeftBoxMotion.intervalCutoff (-13/4) (5/4) (p 1)*
      TwoBoxLeftBoxMotion.intervalCutoff (-5/4) (5/4) (p 2)

theorem translationField_eq_cutoff (m : ℕ) (t : ℝ) (p : R3) :
    TwoBoxRightBoxMotion.translationField m (t,p)=
      (translationCutoff m p*deriv Real.smoothTransition t) • TwoBoxRightBoxMotion.translationShift m := rfl

theorem translationCutoff_nonneg (m : ℕ) (p : R3) : 0≤translationCutoff m p := by
  exact mul_nonneg (mul_nonneg (TwoBoxLeftBoxMotion.intervalCutoff_bounds _ _ _).1
    (TwoBoxLeftBoxMotion.intervalCutoff_bounds _ _ _).1) (TwoBoxLeftBoxMotion.intervalCutoff_bounds _ _ _).1

theorem translationCutoff_one_of_track (m : ℕ) {p : R3}
    (hp : p∈TwoBoxRightBoxMotion.translationTrack m) : translationCutoff m p=1 := by
  have hx : p 0∈Icc (7/4:ℝ) (TwoBoxRightBoxMotion.oldCenterX m+5/4) := ⟨hp.1 0,hp.2 0⟩
  have hy : p 1∈Icc (-13/4:ℝ) (5/4) := ⟨hp.1 1,hp.2 1⟩
  have hz : p 2∈Icc (-5/4:ℝ) (5/4) := ⟨hp.1 2,hp.2 2⟩
  simp only [translationCutoff,TwoBoxLeftBoxMotion.intervalCutoff_eq_one hx,
    TwoBoxLeftBoxMotion.intervalCutoff_eq_one hy,TwoBoxLeftBoxMotion.intervalCutoff_eq_one hz,mul_one]

/-- Actual fixed left halfspace of the translation, stronger than K protection. -/
theorem translationMotion_fixed_left (m : ℕ) {p : R3} (hp : p 0≤3/2) (t : ℝ) :
    TwoBoxRightBoxMotion.translationMotion m t p=p := by
  have hcut : translationCutoff m p=0 := by
    have hx : TwoBoxLeftBoxMotion.intervalCutoff (7/4) (TwoBoxRightBoxMotion.oldCenterX m+5/4) (p 0)=0 :=
      TwoBoxLeftBoxMotion.intervalCutoff_zero_left (by linarith)
    simp only [translationCutoff,hx,zero_mul]
  apply normedTimeDependentFlow_eq_solution (TwoBoxRightBoxMotion.translationField m)
    (TwoBoxRightBoxMotion.translationField_smooth m) (TwoBoxRightBoxMotion.translationField_compact m) (γ:=fun _=>p)
  · intro s
    rw [translationField_eq_cutoff,hcut,zero_mul,zero_smul]
    exact hasDerivAt_const s p
  · rfl

/-- Native bijectivity and the actual fixed halfspace prohibit crossing its boundary. -/
theorem translationMotion_x_gt_barrier (m : ℕ) {p : R3} (hp : 3/2<p 0) (t : ℝ) :
    3/2<TwoBoxRightBoxMotion.translationMotion m t p 0 := by
  by_contra h
  have hf := translationMotion_fixed_left m (not_lt.mp h) t
  have he : p=TwoBoxRightBoxMotion.translationMotion m t p :=
    (TwoBoxRightBoxMotion.translationMotion m t).injective hf.symm
  have hx := congrFun he 0
  linarith

/-- A genuine all-point first integral of the actual supported translation flow. -/
def translationCharacter (m : ℕ) (p : R3) : ℝ :=
  2*p 0-TwoBoxRightBoxMotion.translationShift m 0*p 1

theorem translationField_character (m : ℕ) (t : ℝ) (p : R3) :
    2*TwoBoxRightBoxMotion.translationField m (t,p) 0-
      TwoBoxRightBoxMotion.translationShift m 0*TwoBoxRightBoxMotion.translationField m (t,p) 1=0 := by
  rw [translationField_eq_cutoff]
  change 2*((translationCutoff m p*deriv Real.smoothTransition t)*
    TwoBoxRightBoxMotion.translationShift m 0)-TwoBoxRightBoxMotion.translationShift m 0*
      ((translationCutoff m p*deriv Real.smoothTransition t)*2)=0
  ring

theorem translationMotion_character (m : ℕ) (t : ℝ) (p : R3) :
    translationCharacter m (TwoBoxRightBoxMotion.translationMotion m t p)=translationCharacter m p := by
  have hd : ∀s,HasDerivAt (fun u=>translationCharacter m (TwoBoxRightBoxMotion.translationMotion m u p)) 0 s := by
    intro s
    have h := normedTimeDependentFlow_hasDerivAt (TwoBoxRightBoxMotion.translationField m)
      (TwoBoxRightBoxMotion.translationField_smooth m) (TwoBoxRightBoxMotion.translationField_compact m) p s
    have hx := (hasDerivAt_pi.mp h (0:Fin 3)).const_mul 2
    have hy := (hasDerivAt_pi.mp h (1:Fin 3)).const_mul (TwoBoxRightBoxMotion.translationShift m 0)
    convert! hx.sub hy using 1
    simp only [translationField_character]
  have h := is_const_of_deriv_eq_zero (fun s=>(hd s).differentiableAt) (fun s=>(hd s).deriv) t 0
  simpa only [TwoBoxRightBoxMotion.translationMotion_zero] using h

theorem translationMotion_x_antitone (m : ℕ) (p : R3) :
    Antitone (fun t=>TwoBoxRightBoxMotion.translationMotion m t p 0) := by
  have hd : ∀s,HasDerivAt (fun t=>TwoBoxRightBoxMotion.translationMotion m t p 0)
      (TwoBoxRightBoxMotion.translationField m (s,TwoBoxRightBoxMotion.translationMotion m s p) 0) s :=
    fun s=>hasDerivAt_pi.mp (normedTimeDependentFlow_hasDerivAt (TwoBoxRightBoxMotion.translationField m)
      (TwoBoxRightBoxMotion.translationField_smooth m) (TwoBoxRightBoxMotion.translationField_compact m) p s) 0
  apply antitone_of_deriv_nonpos (fun s=>(hd s).differentiableAt)
  intro s
  rw [(hd s).deriv,translationField_eq_cutoff]
  change (translationCutoff m (TwoBoxRightBoxMotion.translationMotion m s p)*deriv Real.smoothTransition s)*
    TwoBoxRightBoxMotion.translationShift m 0≤0
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (translationCutoff_nonneg m _) Real.smoothTransition.monotone.deriv_nonneg
  · dsimp [TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX]
    linarith [width_ge_two m]

/-- Actual m2 middle-V endpoints land strictly within the translation cutoff transition. -/
theorem translation_middleV_x_bounds {x : ℝ} (hx : x∈Icc (7:ℝ) 9) :
    3/2<TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0] 0 ∧
      TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0] 0<7/4 := by
  let p : R3 := ![x,-1,0]
  have hb : 3/2<p 0 := by change 3/2<x;linarith [hx.1]
  refine ⟨translationMotion_x_gt_barrier 2 hb 1,?_⟩
  by_contra hfinal
  have hfinal : 7/4≤TwoBoxRightBoxMotion.translationMotion 2 1 p 0 := not_lt.mp hfinal
  have hchar : ∀t,2*TwoBoxRightBoxMotion.translationMotion 2 t p 0+
      10*TwoBoxRightBoxMotion.translationMotion 2 t p 1=2*x-10 := by
    intro t
    have h := translationMotion_character 2 t p
    norm_num [translationCharacter,TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX,width,p] at h
    exact h
  have htrack : ∀t∈Icc (0:ℝ) 1,TwoBoxRightBoxMotion.translationMotion 2 t p∈TwoBoxRightBoxMotion.translationTrack 2 := by
    intro t ht
    have hlo := (translationMotion_x_antitone 2 p) ht.2
    have hhi := (translationMotion_x_antitone 2 p) ht.1
    dsimp only at hlo hhi
    rw [TwoBoxRightBoxMotion.translationMotion_zero] at hhi
    have hz := TwoBoxRightBoxMotion.translationMotion_z 2 t p
    constructor
    · intro i
      fin_cases i
      · change 7/4≤TwoBoxRightBoxMotion.translationMotion 2 t p 0
        linarith
      · change -13/4≤TwoBoxRightBoxMotion.translationMotion 2 t p 1
        have hc := hchar t
        change TwoBoxRightBoxMotion.translationMotion 2 t p 0≤x at hhi
        linarith
      · change -5/4≤TwoBoxRightBoxMotion.translationMotion 2 t p 2
        change TwoBoxRightBoxMotion.translationMotion 2 t p 2=0 at hz
        linarith
    · intro i
      fin_cases i
      · change TwoBoxRightBoxMotion.translationMotion 2 t p 0≤TwoBoxRightBoxMotion.oldCenterX 2+5/4
        norm_num [TwoBoxRightBoxMotion.oldCenterX,width]
        change TwoBoxRightBoxMotion.translationMotion 2 t p 0≤x at hhi
        linarith [hx.2]
      · change TwoBoxRightBoxMotion.translationMotion 2 t p 1≤5/4
        have hc := hchar t
        linarith [hx.2]
      · change TwoBoxRightBoxMotion.translationMotion 2 t p 2≤5/4
        change TwoBoxRightBoxMotion.translationMotion 2 t p 2=0 at hz
        linarith
  have hd : ∀t,HasDerivAt (fun t=>TwoBoxRightBoxMotion.translationMotion 2 t p 0-(x-10*Real.smoothTransition t)) 0 t := by
    intro t
    have hf := hasDerivAt_pi.mp (normedTimeDependentFlow_hasDerivAt (TwoBoxRightBoxMotion.translationField 2)
      (TwoBoxRightBoxMotion.translationField_smooth 2) (TwoBoxRightBoxMotion.translationField_compact 2) p t) (0:Fin 3)
    change HasDerivAt (fun t=>TwoBoxRightBoxMotion.translationMotion 2 t p 0)
      (TwoBoxRightBoxMotion.translationField 2 (t,TwoBoxRightBoxMotion.translationMotion 2 t p) 0) t at hf
    have htau : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) t).hasDerivAt
    have hg : HasDerivAt (fun t : ℝ=>x-10*Real.smoothTransition t)
        (-(10*deriv Real.smoothTransition t)) t := by
      convert! (hasDerivAt_const t x).sub (htau.const_mul 10) using 1
      simp
    have he : TwoBoxRightBoxMotion.translationField 2 (t,TwoBoxRightBoxMotion.translationMotion 2 t p) 0=
        -10*deriv Real.smoothTransition t := by
      rw [translationField_eq_cutoff]
      by_cases h0 : t≤0
      · rw [TwoBoxNumeratorCaps.transition_deriv_zero_of_nonpos h0]
        simp
      · by_cases h1 : 1≤t
        · rw [TwoBoxNumeratorCaps.transition_deriv_zero_of_one_le h1]
          simp
        · rw [translationCutoff_one_of_track 2 (htrack t ⟨(not_le.mp h0).le,(not_le.mp h1).le⟩)]
          norm_num [TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX,width]
          ring
    convert! hf.sub hg using 1
    rw [he]
    ring
  have he := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) 1 0
  simp only [TwoBoxRightBoxMotion.translationMotion_zero,Real.smoothTransition.one,
    Real.smoothTransition.zero,p,Matrix.cons_val_zero] at he
  linarith [hx.2]

/-- A literal lower-x support exclusion for the frozen shrink field. -/
theorem shrinkMotion_fixed_below_support (m : ℕ) {p : R3}
    (hp : p 0<width m+7/2) (t : ℝ) : TwoBoxRightBoxMotion.shrinkMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (TwoBoxRightBoxMotion.shrinkField m)
    (TwoBoxRightBoxMotion.shrinkField_smooth m) (TwoBoxRightBoxMotion.shrinkField_compact m) (γ:=fun _=>p)
  · intro s
    have hz : TwoBoxRightBoxMotion.shrinkField m (s,p)=0 := by
      by_contra h
      have hb := (TwoBoxRightBoxMotion.shrinkField_support_bounds m h).2.1.1
      exact (not_le.mpr hp) hb
    rw [hz]
    exact hasDerivAt_const s p
  · rfl

/-- Exact positive quarter-turn on the actual radial and height plateaux. -/
theorem rotationMotion_final_of_plateau {p : R3} (hz : p 2=0)
    (hr : TwoBoxRightBoxMotion.rotationRadiusSq p≤13/4) :
    TwoBoxRightBoxMotion.rotationMotion 1 p=TwoBoxRightBoxMotion.quarterAboutCenter p := by
  have hh : TwoBoxLeftBoxMotion.heightCutoff (p 2)=1 := by
    apply TwoBoxLeftBoxMotion.heightCutoff_eq_one
    rw [hz]
    norm_num
  have ha : TwoBoxRightBoxMotion.rotationAngle 1 p=Real.pi/2 := by
    rw [TwoBoxRightBoxMotion.rotationAngle,Real.smoothTransition.one,hh,
      TwoBoxRightBoxMotion.radialCutoff_eq_one hr]
    ring
  rw [TwoBoxRightBoxMotion.rotationMotion_coordinates,ha]
  simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,
    TwoBoxRightBoxMotion.quarterAboutCenter,zero_mul,one_mul,add_zero]

/-- The actual m2 middle-V points are unchanged by the first two stages. -/
theorem motion_middleV_first_stages {x : ℝ} (hx : x∈Icc (7:ℝ) 9) :
    TwoBoxRightBoxMotion.twoBoxMotion 2 1 ![x,-1,0]=
      TwoBoxRightBoxMotion.rotationMotion 1 (TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0]) := by
  rw [TwoBoxRightBoxMotion.twoBoxMotion_apply,TwoBoxRightBoxMotion.stageClock_one,
    TwoBoxRightBoxMotion.stageClock_one,TwoBoxRightBoxMotion.stageClock_one,TwoBoxRightBoxMotion.stageClock_one,
    TwoBoxLeftBoxMotion.leftMotion_fixed_right 2 (by norm_num [width];linarith [hx.1]),
    shrinkMotion_fixed_below_support 2 (by change x<width 2+7/2;norm_num [width];linarith [hx.2])]

/-- Literal physical V functional; no ordering property of a plane diffeomorphism is assumed. -/
def lambdaV (p : R3) : ℝ := -p 0-p 1

/-- The actual m2 translation endpoint lies on the genuine radial plateau. -/
theorem translation_middleV_rotation_plateau {x : ℝ} (hx : x∈Icc (7:ℝ) 9) :
    TwoBoxRightBoxMotion.rotationRadiusSq (TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0])<13/4 := by
  let q := TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0]
  have hb : 3/2<q 0 ∧ q 0<7/4 := translation_middleV_x_bounds hx
  have hc : 2*q 0+10*q 1=2*x-10 := by
    have h := translationMotion_character 2 1 ![x,-1,0]
    norm_num [translationCharacter,TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX,width] at h
    exact h
  have hy : 0<q 1 ∧ q 1<1/2 := ⟨by linarith [hx.1,hb.2],by linarith [hx.2,hb.1]⟩
  have hX := mul_pos (sub_pos.mpr hb.1) (sub_pos.mpr (show q 0<(9/2:ℝ) by linarith [hb.2]))
  have hY := mul_pos (show 0<q 1+1/2 by linarith [hy.1]) (sub_pos.mpr hy.2)
  change (q 0-3)^2+(q 1)^2<13/4
  nlinarith

/-- Actual formula for V after the complete frozen motion, at m2 middle points. -/
theorem motion_middleV_lambda {x : ℝ} (hx : x∈Icc (7:ℝ) 9) :
    lambdaV (TwoBoxRightBoxMotion.twoBoxMotion 2 1 ![x,-1,0])=
      TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0] 1-
        TwoBoxRightBoxMotion.translationMotion 2 1 ![x,-1,0] 0 := by
  rw [motion_middleV_first_stages hx,
    rotationMotion_final_of_plateau (by simpa using TwoBoxRightBoxMotion.translationMotion_z 2 1 ![x,-1,0])
      (translation_middleV_rotation_plateau hx).le]
  simp only [lambdaV,TwoBoxRightBoxMotion.quarterAboutCenter,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem gamma0_V_quarter_formula : gamma0 2 1 (1/4)=
    TwoBoxRightBoxMotion.twoBoxMotion 2 1 ![9,-1,0] := by
  rw [gamma0_eq_motion_baseline 2 1 (by norm_num),old_V_baseline 2 (by norm_num)]
  norm_num [width]

theorem gamma0_V_three_quarters_formula : gamma0 2 1 (3/4)=
    TwoBoxRightBoxMotion.twoBoxMotion 2 1 ![7,-1,0] := by
  rw [gamma0_eq_motion_baseline 2 1 (by norm_num),old_V_baseline 2 (by norm_num)]
  norm_num [width]

theorem gamma0_V_quarter_lambda_bound : (-13/10:ℝ)<lambdaV (gamma0 2 1 (1/4)) := by
  rw [gamma0_V_quarter_formula,motion_middleV_lambda (by norm_num : (9:ℝ)∈Icc 7 9)]
  have hb := translation_middleV_x_bounds (by norm_num : (9:ℝ)∈Icc 7 9)
  have hc := translationMotion_character 2 1 ![9,-1,0]
  norm_num [translationCharacter,TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX,width] at hc
  linarith [hb.2]

theorem gamma0_V_three_quarters_lambda_bound : lambdaV (gamma0 2 1 (3/4))<(-7/5:ℝ) := by
  rw [gamma0_V_three_quarters_formula,motion_middleV_lambda (by norm_num : (7:ℝ)∈Icc 7 9)]
  have hb := translation_middleV_x_bounds (by norm_num : (7:ℝ)∈Icc 7 9)
  have hc := translationMotion_character 2 1 ![7,-1,0]
  norm_num [translationCharacter,TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX,width] at hc
  linarith [hb.1]

/-- Verified target-range reversal of the proposed V functional certificate. -/
theorem gamma0_V_lambda_reversal : lambdaV (gamma0 2 1 (3/4))<lambdaV (gamma0 2 1 (1/4)) := by
  linarith [gamma0_V_quarter_lambda_bound,gamma0_V_three_quarters_lambda_bound]

theorem gamma0_V_lambda_not_strictMono : ¬StrictMono (fun s=>lambdaV (gamma0 2 1 s)) := by
  intro h
  have hh := h (by norm_num : (1/4:ℝ)<3/4)
  exact (not_lt_of_gt gamma0_V_lambda_reversal) hh

/-- Target V has the actual increasing clock functional on its whole closed interval. -/
theorem gamma1_V_lambda (m : ℕ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    lambdaV (gamma1 m 1 s)=2*targetParameter m 1 s-1 := by
  rw [gamma1_eq_actualConnection m 1 hs]
  have hc := TwoBoxTangleClosure.lowerConnectionClock_lowerConnection (targetParameter m 1 s)
  change (1-TwoBoxTangleClosure.lowerConnection (targetParameter m 1 s) 0-
    TwoBoxTangleClosure.lowerConnection (targetParameter m 1 s) 1)/2=targetParameter m 1 s at hc
  change -TwoBoxTangleClosure.lowerConnection (targetParameter m 1 s) 0-
    TwoBoxTangleClosure.lowerConnection (targetParameter m 1 s) 1=2*targetParameter m 1 s-1
  linarith

theorem gamma1_V_lambda_strictMonoOn (m : ℕ) : StrictMonoOn (fun s=>lambdaV (gamma1 m 1 s)) (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  dsimp only
  rw [gamma1_V_lambda m hs,gamma1_V_lambda m ht]
  linarith [targetParameter_strictMono m 1 hst]

private theorem cornerCube_outside_fat (m : ℕ) (i : Fin 8) {p : R3}
    (hp : p∈DoubleTwistRegions.cornerCube m i) :
    p∉TwoBoxLeftBoxMotion.leftFatBox m ∧ p∉TwoBoxRightBoxMotion.shrinkBox m := by
  have hpx := (DoubleTwistRegions.mem_cornerCube_iff m i p).mp hp 0
  have hw := width_ge_two m
  constructor
  · intro h
    have hx0 := h.1.1
    have hx1 := h.1.2
    fin_cases i <;> norm_num [cornerPoint,radius] at hpx <;> linarith
  · intro h
    rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox] at h
    have hx0 := h.1.1
    have hx1 := h.1.2
    fin_cases i <;> norm_num [cornerPoint,radius] at hpx <;> linarith

private theorem trimmed_run_outside_fat (m : ℕ) (j : Fin 4) (r : Fin 9) {t : ℝ}
    (ht : t∈Ioo (TwoBoxSourceClock.connectorStart m j+1/4)
      (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-1/4))
    (hr : t∈DoubleTwistIntervals.runInterval m r) :
    DoubleTwistPieceData.runAffine m r t∉TwoBoxLeftBoxMotion.leftFatBox m ∧
      DoubleTwistPieceData.runAffine m r t∉TwoBoxRightBoxMotion.shrinkBox m := by
  have hw := width_ge_two m
  constructor
  · intro h
    have hx0 := h.1.1
    have hx1 := h.1.2
    have hy0 := h.2.1.1
    have hy1 := h.2.1.2
    fin_cases j <;> fin_cases r
    all_goals dsimp only at ht hr hx0 hx1 hy0 hy1
    all_goals norm_num [TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength] at ht
    all_goals norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
      DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,
      cornerTime,radius,period] at hr
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hx0
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hx1
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hy0
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hy1
    all_goals linarith
  · intro h
    rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox] at h
    have hx0 := h.1.1
    have hx1 := h.1.2
    have hy0 := h.2.1.1
    have hy1 := h.2.1.2
    fin_cases j <;> fin_cases r
    all_goals dsimp only at ht hr hx0 hx1 hy0 hy1
    all_goals norm_num [TwoBoxSourceClock.connectorStart,TwoBoxSourceClock.connectorLength] at ht
    all_goals norm_num [DoubleTwistIntervals.runInterval,DoubleTwistIntervals.runStart,
      DoubleTwistIntervals.runEnd,DoubleTwistIntervals.cornerStart,DoubleTwistIntervals.cornerEnd,
      cornerTime,radius,period] at hr
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hx0
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hx1
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hy0
    all_goals norm_num [DoubleTwistPieceData.runAffine,period] at hy1
    all_goals linarith

/-- Entire actual trimmed connector baseline is outside both original closed fat boxes. -/
theorem baseline_trimmed_connector_outside_fat (m : ℕ) (j : Fin 4) {t : ℝ}
    (ht : t∈Ioo (TwoBoxSourceClock.connectorStart m j+1/4)
      (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-1/4)) :
    baseline m t∉TwoBoxLeftBoxMotion.leftFatBox m ∧
      baseline m t∉TwoBoxRightBoxMotion.shrinkBox m := by
  have hb := connector_clock_bounds m j
  have htP : t∈Icc (0:ℝ) (period m) := ⟨by linarith [ht.1,hb.1],by linarith [ht.2,hb.2]⟩
  rcases DoubleTwistIntervals.source_interval_cover_closed m t htP with ⟨r,hr⟩|⟨i,hi⟩
  · rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m r t hr]
    exact trimmed_run_outside_fat m j r ht hr
  · rw [DoubleTwistPieceEvaluations.baseline_eq_corner m i t hi]
    exact cornerCube_outside_fat m i (DoubleTwistPieceData.cornerCurve_mem_cornerCube m i t hi)

/-- Actual normalized trimming fraction corresponding to old clock distance1/4. -/
def trimFraction (m : ℕ) (j : Fin 4) : ℝ := 1/(4*TwoBoxSourceClock.connectorLength m j)

theorem trimFraction_pos (m : ℕ) (j : Fin 4) : 0<trimFraction m j :=
  div_pos (by norm_num) (mul_pos (by norm_num) (oldLength_pos m j))

theorem trimFraction_lt_half (m : ℕ) (j : Fin 4) : trimFraction m j<1/2 := by
  unfold trimFraction
  apply (div_lt_iff₀ (mul_pos (by norm_num) (oldLength_pos m j))).2
  linarith [TwoBoxSourceClock.connectorLength_ge_four m j]

theorem trimmed_source_mem (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Ioo (trimFraction m j) (1-trimFraction m j)) : s∈Icc (0:ℝ) 1 :=
  ⟨by linarith [hs.1,trimFraction_pos m j],by linarith [hs.2,trimFraction_pos m j]⟩

theorem trimmed_oldClock_mem (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Ioo (trimFraction m j) (1-trimFraction m j)) :
    oldClock m j s∈Ioo (TwoBoxSourceClock.connectorStart m j+1/4)
      (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j-1/4) := by
  have hlo := mul_lt_mul_of_pos_left hs.1 (oldLength_pos m j)
  have hhi := mul_lt_mul_of_pos_left hs.2 (oldLength_pos m j)
  have he : TwoBoxSourceClock.connectorLength m j*trimFraction m j=1/4 := by
    unfold trimFraction
    field_simp [(oldLength_pos m j).ne']
  unfold oldClock
  rw [he] at hlo
  rw [mul_sub,he,mul_one] at hhi
  exact ⟨by linarith,by linarith⟩

/-- All four actual trimmed post-flow connectors avoid both exact image fat rectangles. -/
theorem gamma0_trimmed_outside_images (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Ioo (trimFraction m j) (1-trimFraction m j)) :
    gamma0 m j s∉leftImageFat m ∧ gamma0 m j s∉rightImageFat m := by
  rw [gamma0_outside_leftImageFat_iff m j (trimmed_source_mem m j hs),
    gamma0_outside_rightImageFat_iff m j (trimmed_source_mem m j hs)]
  exact baseline_trimmed_connector_outside_fat m j (trimmed_oldClock_mem m j hs)

/-- Genuine projected exclusion for any low-height point in the exact left image rectangle. -/
theorem gamma0_trimmed_project_ne_leftImage (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Ioo (trimFraction m j) (1-trimFraction m j)) {p : R3} (hp : p∈leftImageFat m) :
    projectedPlane (gamma0 m j s)≠projectedPlane p := by
  intro he
  apply (gamma0_trimmed_outside_images m j hs).1
  have hx : gamma0 m j s 0=p 0 := congrFun he 0
  have hy : gamma0 m j s 1=p 1 := congrFun he 1
  have hz := gamma0_height_zero m j (trimmed_source_mem m j hs)
  change _∧_∧_
  rw [hx,hy,hz]
  exact ⟨hp.1,hp.2.1,by norm_num⟩

/-- Genuine projected exclusion for any low-height point in the exact right image rectangle. -/
theorem gamma0_trimmed_project_ne_rightImage (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Ioo (trimFraction m j) (1-trimFraction m j)) {p : R3} (hp : p∈rightImageFat m) :
    projectedPlane (gamma0 m j s)≠projectedPlane p := by
  intro he
  apply (gamma0_trimmed_outside_images m j hs).2
  have hx : gamma0 m j s 0=p 0 := congrFun he 0
  have hy : gamma0 m j s 1=p 1 := congrFun he 1
  have hz := gamma0_height_zero m j (trimmed_source_mem m j hs)
  change _∧_∧_
  rw [hx,hy,hz]
  exact ⟨hp.1,hp.2.1,by norm_num⟩

private theorem targetLength_pos (j : Fin 4) : 0<TwoBoxSourceClock.targetLength j := by
  fin_cases j <;> norm_num [TwoBoxSourceClock.targetLength]

private theorem bend_interior_pos {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0<TwoBoxTangleClosure.terminalBend u 0 ∧ 0<TwoBoxTangleClosure.terminalBend u 1 := by
  have hy := mul_pos (sub_pos.mpr hu.2) (Real.smoothTransition.pos_of_pos hu.1)
  change 0<u+(1-u)*Real.smoothTransition u ∧ 0<(1-u)*Real.smoothTransition u
  exact ⟨by linarith [hu.1],hy⟩

/-- Genuine outward target start collars at their actual nonlinear source clock. -/
theorem actualConnection_start_outward (j : Fin 4) {u : ℝ}
    (hu : u∈Ioc (0:ℝ) (TwoBoxSourceClock.targetLength j/4)) :
    0<outwardDistance j 0 (TwoBoxClosedCurve.actualConnection j u) := by
  fin_cases j
  · have hb := bend_interior_pos (u:=u/2) ⟨by linarith [hu.1],by norm_num [TwoBoxSourceClock.targetLength] at hu;linarith [hu.2]⟩
    change 0<TwoBoxTangleClosure.upperConnection u 0+2
    simp only [TwoBoxTangleClosure.upperConnection,Matrix.cons_val_zero]
    linarith [hb.1]
  · have hb := bend_interior_pos (u:=(2-u)/2) ⟨by norm_num [TwoBoxSourceClock.targetLength] at hu;linarith [hu.2],by linarith [hu.1]⟩
    change 0< -TwoBoxTangleClosure.lowerConnection u 1-1
    simp only [TwoBoxTangleClosure.lowerConnection,TwoBoxTangleClosure.upperConnection,Matrix.cons_val_one,Matrix.cons_val_zero]
    linarith [hb.2]
  · have hu3 : 0<u ∧ u<3 := by norm_num [TwoBoxSourceClock.targetLength] at hu;constructor <;> linarith [hu.1,hu.2]
    have hb := bend_interior_pos (u:=(3-u)/3) ⟨by linarith [hu3.2],by linarith [hu3.1]⟩
    change 0< -TwoBoxNumeratorCaps.bottomCap u 0-4
    rw [TwoBoxNumeratorCaps.bottomCap,TwoBoxNumeratorCaps.topCap_eq_leftCorner (by linarith : 7≤10-u)]
    simp only [TwoBoxNumeratorCaps.flipY,TwoBoxNumeratorCaps.leftCorner,Matrix.cons_val_zero]
    have he : (10-u-7)/3=(3-u)/3 := by ring
    rw [he]
    linarith [hb.2]
  · have hu3 : 0<u ∧ u<3 := by norm_num [TwoBoxSourceClock.targetLength] at hu;constructor <;> linarith [hu.1,hu.2]
    have hb := bend_interior_pos (u:=u/3) ⟨by linarith [hu3.1],by linarith [hu3.2]⟩
    change 0<TwoBoxNumeratorCaps.topCap u 1-1
    rw [TwoBoxNumeratorCaps.topCap_eq_rightCorner hu3.2.le]
    simp only [TwoBoxNumeratorCaps.rightCorner,Matrix.cons_val_one,Matrix.cons_val_zero]
    linarith [hb.1]

/-- Genuine outward target end collars at their actual nonlinear source clock. -/
theorem actualConnection_end_outward (j : Fin 4) {u : ℝ}
    (hu : u∈Ico (3*TwoBoxSourceClock.targetLength j/4) (TwoBoxSourceClock.targetLength j)) :
    0<outwardDistance j 1 (TwoBoxClosedCurve.actualConnection j u) := by
  fin_cases j
  · have hb := bend_interior_pos (u:=u/2) ⟨by norm_num [TwoBoxSourceClock.targetLength] at hu;linarith [hu.1],by norm_num [TwoBoxSourceClock.targetLength] at hu;linarith [hu.2]⟩
    change 0<TwoBoxTangleClosure.upperConnection u 1-1
    simp only [TwoBoxTangleClosure.upperConnection,Matrix.cons_val_one,Matrix.cons_val_zero]
    linarith [hb.2]
  · have hb := bend_interior_pos (u:=(2-u)/2) ⟨by norm_num [TwoBoxSourceClock.targetLength] at hu;linarith [hu.2],by norm_num [TwoBoxSourceClock.targetLength] at hu;linarith [hu.1]⟩
    change 0<TwoBoxTangleClosure.lowerConnection u 0+2
    simp only [TwoBoxTangleClosure.lowerConnection,TwoBoxTangleClosure.upperConnection,Matrix.cons_val_zero]
    linarith [hb.1]
  · have hu10 : 7<u ∧ u<10 := by norm_num [TwoBoxSourceClock.targetLength] at hu;constructor <;> linarith [hu.1,hu.2]
    have hb := bend_interior_pos (u:=(10-u)/3) ⟨by linarith [hu10.2],by linarith [hu10.1]⟩
    change 0< -TwoBoxNumeratorCaps.bottomCap u 1-1
    rw [TwoBoxNumeratorCaps.bottomCap,TwoBoxNumeratorCaps.topCap_eq_rightCorner (by linarith : 10-u≤3)]
    simp only [TwoBoxNumeratorCaps.flipY,TwoBoxNumeratorCaps.rightCorner,Matrix.cons_val_one,Matrix.cons_val_zero]
    linarith [hb.1]
  · have hu10 : 7<u ∧ u<10 := by norm_num [TwoBoxSourceClock.targetLength] at hu;constructor <;> linarith [hu.1,hu.2]
    have hb := bend_interior_pos (u:=(u-7)/3) ⟨by linarith [hu10.1],by linarith [hu10.2]⟩
    change 0< -TwoBoxNumeratorCaps.topCap u 0-4
    rw [TwoBoxNumeratorCaps.topCap_eq_leftCorner hu10.1.le]
    simp only [TwoBoxNumeratorCaps.leftCorner,Matrix.cons_val_zero]
    linarith [hb.2]

theorem inverseTargetParameter_strictMono (m : ℕ) (j : Fin 4) :
    StrictMono (inverseTargetParameter m j) := by
  intro u v huv
  by_contra h
  have hh := (targetParameter_strictMono m j).monotone (not_lt.mp h)
  rw [targetParameter_inverse,targetParameter_inverse] at hh
  exact (not_le.mpr huv) hh

@[simp] theorem inverseTargetParameter_zero (m : ℕ) (j : Fin 4) : inverseTargetParameter m j 0=0 :=
  (targetParameter_strictMono m j).injective (by rw [targetParameter_inverse,targetParameter_zero])

@[simp] theorem inverseTargetParameter_end (m : ℕ) (j : Fin 4) :
    inverseTargetParameter m j (TwoBoxSourceClock.targetLength j)=1 :=
  (targetParameter_strictMono m j).injective (by rw [targetParameter_inverse,targetParameter_one])

/-- Actual common start collar size; both choices use the genuine inverse clock. -/
def commonStartCollar (m : ℕ) (j : Fin 4) : ℝ :=
  min (1/(8*TwoBoxSourceClock.connectorLength m j))
    (inverseTargetParameter m j (TwoBoxSourceClock.targetLength j/4))

/-- Actual common end collar size; no linear target clock is substituted. -/
def commonEndCollar (m : ℕ) (j : Fin 4) : ℝ :=
  min (1/(8*TwoBoxSourceClock.connectorLength m j))
    (1-inverseTargetParameter m j (3*TwoBoxSourceClock.targetLength j/4))

theorem commonStartCollar_pos (m : ℕ) (j : Fin 4) : 0<commonStartCollar m j := by
  apply lt_min
  · exact div_pos (by norm_num) (mul_pos (by norm_num) (oldLength_pos m j))
  · have h := inverseTargetParameter_strictMono m j (show (0:ℝ)<TwoBoxSourceClock.targetLength j/4 by linarith [targetLength_pos j])
    simpa only [inverseTargetParameter_zero] using h

theorem commonEndCollar_pos (m : ℕ) (j : Fin 4) : 0<commonEndCollar m j := by
  apply lt_min
  · exact div_pos (by norm_num) (mul_pos (by norm_num) (oldLength_pos m j))
  · have h := inverseTargetParameter_strictMono m j (show 3*TwoBoxSourceClock.targetLength j/4<TwoBoxSourceClock.targetLength j by linarith [targetLength_pos j])
    rw [inverseTargetParameter_end] at h
    linarith

private theorem common_collar_clock_bound (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : 0<s) (hb : s≤1/(8*TwoBoxSourceClock.connectorLength m j)) :
    TwoBoxSourceClock.connectorLength m j*s∈Ioc (0:ℝ) (1/8) := by
  have hm := mul_le_mul_of_nonneg_left hb (oldLength_pos m j).le
  have he : TwoBoxSourceClock.connectorLength m j*(1/(8*TwoBoxSourceClock.connectorLength m j))=1/8 := by
    field_simp [(oldLength_pos m j).ne']
  rw [he] at hm
  exact ⟨mul_pos (oldLength_pos m j) hs,hm⟩

/-- Both actual start arcs have the correct outward side on a proved common source collar. -/
theorem common_start_outward (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Ioc (0:ℝ) (commonStartCollar m j)) :
    0<outwardDistance j 0 (gamma0 m j s) ∧ 0<outwardDistance j 0 (gamma1 m j s) := by
  have hb : s≤1/(8*TwoBoxSourceClock.connectorLength m j) := hs.2.trans (min_le_left _ _)
  have hc := common_collar_clock_bound m j hs.1 hb
  have hs01 : s∈Icc (0:ℝ) 1 := by
    have hd := TwoBoxSourceClock.connectorLength_ge_four m j
    exact ⟨hs.1.le,by nlinarith [hc.2]⟩
  constructor
  · have h := gamma0_start_outward m j hc
    have he : TwoBoxSourceClock.connectorLength m j*s/TwoBoxSourceClock.connectorLength m j=s := by
      field_simp [(oldLength_pos m j).ne']
    rwa [he] at h
  · rw [gamma1_eq_actualConnection m j hs01]
    apply actualConnection_start_outward
    have hp := targetParameter_strictMono m j hs.1
    rw [targetParameter_zero] at hp
    have hh := (targetParameter_strictMono m j).monotone (hs.2.trans (min_le_right _ _))
    rw [targetParameter_inverse] at hh
    exact ⟨hp,hh⟩

/-- Both actual end arcs have the correct outward side on a proved common source collar. -/
theorem common_end_outward (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Ioc (0:ℝ) (commonEndCollar m j)) :
    0<outwardDistance j 1 (gamma0 m j (1-s)) ∧ 0<outwardDistance j 1 (gamma1 m j (1-s)) := by
  have hb : s≤1/(8*TwoBoxSourceClock.connectorLength m j) := hs.2.trans (min_le_left _ _)
  have hc := common_collar_clock_bound m j hs.1 hb
  have hs01 : 1-s∈Icc (0:ℝ) 1 := by
    have hd := TwoBoxSourceClock.connectorLength_ge_four m j
    exact ⟨by nlinarith [hc.2],by linarith [hs.1]⟩
  constructor
  · have h := gamma0_end_outward m j hc
    have he : TwoBoxSourceClock.connectorLength m j*s/TwoBoxSourceClock.connectorLength m j=s := by
      field_simp [(oldLength_pos m j).ne']
    rwa [he] at h
  · rw [gamma1_eq_actualConnection m j hs01]
    apply actualConnection_end_outward
    have hp := targetParameter_strictMono m j (show 1-s<1 by linarith [hs.1])
    rw [targetParameter_one] at hp
    have hh := (targetParameter_strictMono m j).monotone
      (show inverseTargetParameter m j (3*TwoBoxSourceClock.targetLength j/4)≤1-s by
        have hd := hs.2.trans (min_le_right _ _)
        linarith)
    rw [targetParameter_inverse] at hh
    exact ⟨hh,hp⟩
end KnotHolonomy.Family.TwoBoxConnectorArcData