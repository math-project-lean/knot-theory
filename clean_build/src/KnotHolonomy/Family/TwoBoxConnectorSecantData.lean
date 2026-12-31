import KnotHolonomy.Family.TwoBoxConnectorJetData
import KnotHolonomy.Geometry.SymmetricSecant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual reflected secants and local lifted connectors. All family geometry is
proved from the literal frozen curves. No embedding/nonvanishing/movie certificate
is stored in a structure. The all-time circle movie remains a separate construction. -/

noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Family.TwoBoxConnectorSecantData
open TwoBoxConnectorArcData
open TwoBoxConnectorJetData

abbrev R3 := TwoBoxConnectorArcData.R3

def complexPoint (p : R3) : ℂ := (p 0 : ℂ)+Complex.I*(p 1 : ℂ)

private theorem complexPoint_re (p : R3) : (complexPoint p).re=p 0 := by simp [complexPoint]
private theorem complexPoint_im (p : R3) : (complexPoint p).im=p 1 := by simp [complexPoint]

private def planeToComplex : (Fin 2→ℝ)→L[ℝ]ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0))+
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1))

private theorem planeToComplex_apply (p : Fin 2→ℝ) : planeToComplex p=(p 0:ℂ)+Complex.I*(p 1:ℂ) := by
  rfl

private theorem planeToComplex_injective : Injective planeToComplex := by
  intro p q h
  have hr:=congrArg Complex.re h
  have hi:=congrArg Complex.im h
  simp only [planeToComplex_apply] at hr hi
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,zero_mul,
    Complex.I_im,Complex.ofReal_im,mul_zero,sub_self,add_zero] at hr
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,zero_mul,
    Complex.I_im,Complex.ofReal_re,one_mul,zero_add] at hi
  ext i
  fin_cases i
  · exact hr
  · exact hi

private theorem complexPoint_project (p : R3) : complexPoint p=planeToComplex (projectedPlane p) := rfl

private theorem complexPoint_smooth : ContDiff ℝ ∞ complexPoint := by
  unfold complexPoint
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)))

def planeCurve (m : ℕ) (j : Fin 4) (b : Fin 2) : ℝ→ℂ :=
  ![fun s=>complexPoint (gamma0 m j s),fun s=>complexPoint (gamma1 m j s)] b

def secantDomain (m : ℕ) (j : Fin 4) : Set ℝ := Ioo (-boxSideCollar m j) (1+boxSideCollar m j)

def symmetricSecant (m : ℕ) (j : Fin 4) (b : Fin 2) : ℝ→ℂ :=
  Geometry.SymmetricSecant.secant (planeCurve m j b)

theorem planeCurve_smooth (m : ℕ) (j : Fin 4) (b : Fin 2) : ContDiff ℝ ∞ (planeCurve m j b) := by
  fin_cases b
  · exact complexPoint_smooth.comp (gamma0_smooth m j)
  · exact complexPoint_smooth.comp (gamma1_smooth m j)

theorem symmetricSecant_smooth (m : ℕ) (j : Fin 4) (b : Fin 2) : ContDiff ℝ ∞ (symmetricSecant m j b) :=
  Geometry.SymmetricSecant.smooth (planeCurve_smooth m j b)

theorem symmetricSecant_difference (m : ℕ) (j : Fin 4) (b : Fin 2) (s : ℝ) :
    ((2*s-1 : ℝ):ℂ)*symmetricSecant m j b s=planeCurve m j b s-planeCurve m j b (1-s) := by
  simpa only [Complex.real_smul,symmetricSecant] using (Geometry.SymmetricSecant.difference (planeCurve_smooth m j b) s).symm

theorem symmetricSecant_midpoint (m : ℕ) (j : Fin 4) (b : Fin 2) :
    symmetricSecant m j b (1/2)=deriv (planeCurve m j b) (1/2) :=
  Geometry.SymmetricSecant.midpoint (planeCurve_smooth m j b)

theorem symmetricSecant_reflect (m : ℕ) (j : Fin 4) (b : Fin 2) (s : ℝ) :
    symmetricSecant m j b (1-s)=symmetricSecant m j b s :=
  Geometry.SymmetricSecant.reflected (planeCurve_smooth m j b) s

private theorem projected_curve_smooth (f : ℝ→R3) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun s=>projectedPlane (f s)) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_pi.mp hf i.castSucc

private theorem complex_deriv_project (f : ℝ→R3) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun r=>complexPoint (f r)) s=planeToComplex (deriv (fun r=>projectedPlane (f r)) s) := by
  have hd := (planeToComplex.hasFDerivAt).comp_hasDerivAt s
    (((projected_curve_smooth f hf).differentiable (by simp) s).hasDerivAt)
  exact hd.deriv

private theorem planeCurve_injOn (m : ℕ) (j : Fin 4) (b : Fin 2) :
    InjOn (planeCurve m j b) (Icc (0:ℝ) 1) := by
  fin_cases b
  · intro s hs t ht h
    apply gamma0_projected_injOn m j hs ht
    apply planeToComplex_injective
    exact h
  · intro s hs t ht h
    apply gamma1_projected_injOn m j hs ht
    apply planeToComplex_injective
    exact h

private theorem planeCurve_regular (m : ℕ) (j : Fin 4) (b : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    deriv (planeCurve m j b) s≠0 := by
  fin_cases b
  · change deriv (fun r=>complexPoint (gamma0 m j r)) s≠0
    rw [complex_deriv_project _ (gamma0_smooth m j)]
    intro h
    exact gamma0_projected_regular m j hs (planeToComplex_injective (by simpa only [map_zero] using h))
  · change deriv (fun r=>complexPoint (gamma1 m j r)) s≠0
    rw [complex_deriv_project _ (gamma1_smooth m j)]
    intro h
    exact gamma1_projected_regular m j hs (planeToComplex_injective (by simpa only [map_zero] using h))

private theorem gamma1_start_box (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (-boxSideCollar m j) 0) :
    gamma1 m j s=boxPoint m (startBox j).1 (startBox j).2 (startBoxSourceParameter m j s) := by
  change targetCircle m (sourcePoint m j s)=_
  rw [sourcePoint_startBox,targetCircle_boxPoint m _ _ (startBoxSourceParameter_mem m j hs)]

private theorem gamma1_end_box (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc 1 (1+boxSideCollar m j)) :
    gamma1 m j s=boxPoint m (endBox j).1 (endBox j).2 (endBoxSourceParameter m j s) := by
  change targetCircle m (sourcePoint m j s)=_
  rw [sourcePoint_endBox,targetCircle_boxPoint m _ _ (endBoxSourceParameter_mem m j hs)]

private theorem planeCurve_left_value (m : ℕ) (j : Fin 4) (b : Fin 2) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) :
    planeCurve m j b s=complexPoint (boxPoint m (startBox j).1 (startBox j).2 (startBoxSourceParameter m j s)) := by
  fin_cases b
  · change complexPoint (gamma0 m j s)=_
    rw [gamma_boxSide_left m j hs,gamma1_start_box m j hs]
  · change complexPoint (gamma1 m j s)=_
    rw [gamma1_start_box m j hs]

private theorem planeCurve_right_value (m : ℕ) (j : Fin 4) (b : Fin 2) {s : ℝ}
    (hs : s∈Icc 1 (1+boxSideCollar m j)) :
    planeCurve m j b s=complexPoint (boxPoint m (endBox j).1 (endBox j).2 (endBoxSourceParameter m j s)) := by
  fin_cases b
  · change complexPoint (gamma0 m j s)=_
    rw [gamma_boxSide_right m j hs,gamma1_end_box m j hs]
  · change complexPoint (gamma1 m j s)=_
    rw [gamma1_end_box m j hs]

private theorem boxPoint_opposite_ne (m : ℕ) (p i q k : Fin 2) (hpq : p≠q) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    complexPoint (boxPoint m p i u)≠complexPoint (boxPoint m q k v) := by
  intro h
  have hx := congrArg Complex.re h
  simp only [complexPoint_re] at hx
  fin_cases p <;> fin_cases q <;> norm_num at hpq
  · change boxPoint m 0 i u 0=boxPoint m 1 k v 0 at hx
    have hl := (boxPoint_left_core m i hu).1
    have hr := (boxPoint_right_core m k hv).1
    linarith [hl.2,hr.1]
  · change boxPoint m 1 i u 0=boxPoint m 0 k v 0 at hx
    have hr := (boxPoint_right_core m i hu).1
    have hl := (boxPoint_left_core m k hv).1
    linarith [hl.2,hr.1]

private theorem planeCurve_left_ne_reflected (m : ℕ) (j : Fin 4) (b : Fin 2) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) : planeCurve m j b s≠planeCurve m j b (1-s) := by
  have ht : 1-s∈Icc 1 (1+boxSideCollar m j) := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rw [planeCurve_left_value m j b hs,planeCurve_right_value m j b ht]
  apply boxPoint_opposite_ne m _ _ _ _ _ (startBoxSourceParameter_mem m j hs) (endBoxSourceParameter_mem m j ht)
  fin_cases j <;> decide

theorem symmetricSecant_ne_zero (m : ℕ) (j : Fin 4) (b : Fin 2) {s : ℝ}
    (hs : s∈secantDomain m j) : symmetricSecant m j b s≠0 := by
  by_cases hc : s∈Icc (0:ℝ) 1
  · exact Geometry.SymmetricSecant.ne_zero_on_Icc (planeCurve_smooth m j b) (planeCurve_injOn m j b)
      (planeCurve_regular m j b (by norm_num)) hc
  · apply Geometry.SymmetricSecant.ne_zero_of_values_ne (planeCurve_smooth m j b)
    by_cases h0 : s≤0
    · exact planeCurve_left_ne_reflected m j b ⟨hs.1.le,h0⟩
    · have h1 : 1≤s := by
        by_contra h
        exact hc ⟨(not_le.mp h0).le,(not_le.mp h).le⟩
      have ht : 1-s∈Icc (-boxSideCollar m j) 0 := ⟨by linarith [hs.2],by linarith⟩
      simpa only [show 1-(1-s)=s by ring] using (planeCurve_left_ne_reflected m j b ht).symm

private theorem planeCurve_zero (m : ℕ) (j : Fin 4) (b : Fin 2) :
    planeCurve m j b 0=complexPoint (initialPoint j) := by
  fin_cases b <;> simp [planeCurve]
private theorem planeCurve_one (m : ℕ) (j : Fin 4) (b : Fin 2) :
    planeCurve m j b 1=complexPoint (terminalPoint j) := by
  fin_cases b <;> simp [planeCurve]

theorem symmetricSecant_endpoints (m : ℕ) (j : Fin 4) (b : Fin 2) :
    symmetricSecant m j b 0=complexPoint (terminalPoint j)-complexPoint (initialPoint j) ∧
      symmetricSecant m j b 1=complexPoint (terminalPoint j)-complexPoint (initialPoint j) := by
  have h0:=Geometry.SymmetricSecant.eq_inv_smul (planeCurve_smooth m j b) (by norm_num : (0:ℝ)≠1/2)
  have h1:=Geometry.SymmetricSecant.eq_inv_smul (planeCurve_smooth m j b) (by norm_num : (1:ℝ)≠1/2)
  simp only [sub_zero,sub_self,planeCurve_zero,planeCurve_one] at h0 h1
  constructor
  · simpa only [symmetricSecant,show (2*(0:ℝ)-1)⁻¹ = -1 by norm_num,neg_one_smul,neg_sub] using h0
  · simpa only [symmetricSecant,show (2*(1:ℝ)-1)⁻¹ = 1 by norm_num,one_smul] using h1


private theorem domain_of_core (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : s∈secantDomain m j :=
  ⟨by linarith [hs.1,boxSideCollar_pos m j],by linarith [hs.2,boxSideCollar_pos m j]⟩

private theorem domain_reflect (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) : 1-s∈secantDomain m j :=
  ⟨by linarith [hs.2],by linarith [hs.1]⟩

private theorem deriv_eq_on_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ→E} {a b t : ℝ} (hab : a<b) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Icc a b)) (ht : t∈Icc a b) : deriv f t=deriv g t := by
  have hdF:=(hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s:=Icc a b)
  have hdG:=(hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s:=Icc a b)
  have hdG' : HasDerivWithinAt f (deriv g t) (Icc a b) t := hdG.congr_of_mem heq ht
  exact UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab t ht) hdF hdG'

private theorem secants_eqOn_left (m : ℕ) (j : Fin 4) :
    EqOn (symmetricSecant m j 1) (symmetricSecant m j 0) (Icc (-boxSideCollar m j) 0) := by
  intro s hs
  have ht : 1-s∈Icc 1 (1+boxSideCollar m j) := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hm : s≠1/2 := by linarith [hs.2]
  change Geometry.SymmetricSecant.secant (planeCurve m j 1) s=Geometry.SymmetricSecant.secant (planeCurve m j 0) s
  rw [Geometry.SymmetricSecant.eq_inv_smul (planeCurve_smooth m j 1) hm,
    Geometry.SymmetricSecant.eq_inv_smul (planeCurve_smooth m j 0) hm,
    planeCurve_left_value m j 1 hs,planeCurve_left_value m j 0 hs,
    planeCurve_right_value m j 1 ht,planeCurve_right_value m j 0 ht]

private theorem secants_eqOn_right (m : ℕ) (j : Fin 4) :
    EqOn (symmetricSecant m j 1) (symmetricSecant m j 0) (Icc 1 (1+boxSideCollar m j)) := by
  intro s hs
  have ht : 1-s∈Icc (-boxSideCollar m j) 0 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have h:=secants_eqOn_left m j ht
  simpa only [symmetricSecant_reflect] using h

private theorem secant_deriv_reflect (m : ℕ) (j : Fin 4) (b : Fin 2) (s : ℝ) :
    deriv (symmetricSecant m j b) (1-s)= -deriv (symmetricSecant m j b) s := by
  have hr := ((symmetricSecant_smooth m j b).differentiable (by simp) (1-s)).hasDerivAt.scomp s
    ((hasDerivAt_id s).const_sub (1:ℝ))
  have he : (fun r=>symmetricSecant m j b (1-r))=symmetricSecant m j b := funext (symmetricSecant_reflect m j b)
  change HasDerivAt (fun r=>symmetricSecant m j b (1-r)) ((-1:ℝ) • deriv (symmetricSecant m j b) (1-s)) s at hr
  rw [he] at hr
  have h:=hr.unique (((symmetricSecant_smooth m j b).differentiable (by simp) s).hasDerivAt)
  simpa only [neg_one_smul,neg_neg] using congrArg Neg.neg h

private def rawLogVelocity (m : ℕ) (j : Fin 4) (s : ℝ) : ℂ :=
  deriv (symmetricSecant m j 1) s/symmetricSecant m j 1 s-
    deriv (symmetricSecant m j 0) s/symmetricSecant m j 0 s

private theorem rawLogVelocity_smoothAt (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    ContDiffAt ℝ ∞ (rawLogVelocity m j) s := by
  have hd1:=(contDiff_infty_iff_deriv.mp (symmetricSecant_smooth m j 1)).2
  have hd0:=(contDiff_infty_iff_deriv.mp (symmetricSecant_smooth m j 0)).2
  unfold rawLogVelocity
  simp only [div_eq_mul_inv]
  exact (hd1.contDiffAt.mul ((symmetricSecant_smooth m j 1).contDiffAt.inv (symmetricSecant_ne_zero m j 1 hs))).sub
    (hd0.contDiffAt.mul ((symmetricSecant_smooth m j 0).contDiffAt.inv (symmetricSecant_ne_zero m j 0 hs)))

private theorem rawLogVelocity_reflect (m : ℕ) (j : Fin 4) (s : ℝ) :
    rawLogVelocity m j (1-s)= -rawLogVelocity m j s := by
  unfold rawLogVelocity
  rw [secant_deriv_reflect,secant_deriv_reflect,symmetricSecant_reflect,symmetricSecant_reflect]
  ring

private theorem rawLogVelocity_zero_left (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) : rawLogVelocity m j s=0 := by
  have hv:=secants_eqOn_left m j hs
  have hd:=deriv_eq_on_closed (by linarith [boxSideCollar_pos m j])
    (symmetricSecant_smooth m j 1) (symmetricSecant_smooth m j 0) (secants_eqOn_left m j) hs
  unfold rawLogVelocity
  rw [hd,hv,sub_self]

private theorem rawLogVelocity_zero_right (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc 1 (1+boxSideCollar m j)) : rawLogVelocity m j s=0 := by
  have hv:=secants_eqOn_right m j hs
  have hd:=deriv_eq_on_closed (by linarith [boxSideCollar_pos m j])
    (symmetricSecant_smooth m j 1) (symmetricSecant_smooth m j 0) (secants_eqOn_right m j) hs
  unfold rawLogVelocity
  rw [hd,hv,sub_self]

private def logVelocity (m : ℕ) (j : Fin 4) (s : ℝ) : ℂ :=
  if s∈Icc (0:ℝ) 1 then rawLogVelocity m j s else 0

private theorem logVelocity_eq_raw (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    logVelocity m j s=rawLogVelocity m j s := by
  by_cases hc : s∈Icc (0:ℝ) 1
  · simp only [logVelocity,ite_eq_left hc]
  · rw [logVelocity,ite_eq_right hc]
    by_cases h0 : s≤0
    · exact (rawLogVelocity_zero_left m j ⟨hs.1.le,h0⟩).symm
    · have h1 : 1≤s := by by_contra h;exact hc ⟨(not_le.mp h0).le,(not_le.mp h).le⟩
      exact (rawLogVelocity_zero_right m j ⟨h1,hs.2.le⟩).symm

private theorem logVelocity_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (logVelocity m j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hc : s∈Icc (0:ℝ) 1
  · have hs:=domain_of_core m j hc
    apply (rawLogVelocity_smoothAt m j hs).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact logVelocity_eq_raw m j hr
  · have hout : s<0 ∨ 1<s := by
      by_cases h0 : s<0
      · exact Or.inl h0
      · exact Or.inr (lt_of_not_ge fun h1=>hc ⟨le_of_not_gt h0,h1⟩)
    apply (show ContDiffAt ℝ ∞ (fun _ : ℝ=>(0:ℂ)) s from contDiffAt_const).congr_of_eventuallyEq
    rcases hout with h0|h1
    · filter_upwards [gt_mem_nhds h0] with r hr
      simp [logVelocity,show r∉Icc (0:ℝ) 1 from fun h=>not_lt_of_ge h.1 hr]
    · filter_upwards [lt_mem_nhds h1] with r hr
      simp [logVelocity,show r∉Icc (0:ℝ) 1 from fun h=>not_lt_of_ge h.2 hr]

private theorem logVelocity_reflect (m : ℕ) (j : Fin 4) (s : ℝ) :
    logVelocity m j (1-s)= -logVelocity m j s := by
  have hc : (1-s∈Icc (0:ℝ) 1)↔s∈Icc (0:ℝ) 1 := by constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  unfold logVelocity
  by_cases hs : s∈Icc (0:ℝ) 1
  · rw [ite_eq_left hs,ite_eq_left (hc.mpr hs),rawLogVelocity_reflect]
  · rw [ite_eq_right hs,ite_eq_right (not_congr hc |>.mpr hs),neg_zero]

private theorem logVelocity_zero_outside (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s≤0 ∨ 1≤s) :
    logVelocity m j s=0 := by
  by_cases hc : s∈Icc (0:ℝ) 1
  · rw [logVelocity,ite_eq_left hc]
    rcases hs with h0|h1
    · have h : s=0 := le_antisymm h0 hc.1
      subst s
      exact rawLogVelocity_zero_left m j ⟨by linarith [boxSideCollar_pos m j],le_rfl⟩
    · have h : s=1 := le_antisymm hc.2 h1
      subst s
      exact rawLogVelocity_zero_right m j ⟨le_rfl,by linarith [boxSideCollar_pos m j]⟩
  · exact ite_eq_right hc

private def logPrimitive (m : ℕ) (j : Fin 4) (s : ℝ) : ℂ := ∫ r in (0:ℝ)..s, logVelocity m j r

private theorem logPrimitive_hasDerivAt (m : ℕ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (logPrimitive m j) (logVelocity m j s) s := by
  have hc:=(logVelocity_smooth m j).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem logPrimitive_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (logPrimitive m j) := by
  apply contDiff_infty_iff_deriv.mpr
  constructor
  · intro s
    exact (logPrimitive_hasDerivAt m j s).differentiableAt
  · rw [show deriv (logPrimitive m j)=logVelocity m j from funext (fun s=>(logPrimitive_hasDerivAt m j s).deriv)]
    exact logVelocity_smooth m j

private theorem logPrimitive_reflect (m : ℕ) (j : Fin 4) (s : ℝ) :
    logPrimitive m j (1-s)=logPrimitive m j s := by
  have hd : ∀r,HasDerivAt (fun t=>logPrimitive m j (1-t)-logPrimitive m j t) 0 r := by
    intro r
    have h:=((logPrimitive_hasDerivAt m j (1-r)).scomp r ((hasDerivAt_id r).const_sub (1:ℝ))).sub
      (logPrimitive_hasDerivAt m j r)
    change HasDerivAt (fun t=>logPrimitive m j (1-t)-logPrimitive m j t) ((-1:ℝ) • logVelocity m j (1-r)-logVelocity m j r) r at h
    simpa only [logVelocity_reflect,neg_one_smul,neg_neg,sub_self] using h
  have h:=is_const_of_deriv_eq_zero (fun r=>(hd r).differentiableAt) (fun r=>(hd r).deriv) s (1/2)
  norm_num only [show (1-(1/2):ℝ)=1/2 by norm_num,sub_self] at h
  exact sub_eq_zero.mp h

private theorem logPrimitive_zero (m : ℕ) (j : Fin 4) : logPrimitive m j 0=0 := by simp [logPrimitive]
private theorem logPrimitive_one (m : ℕ) (j : Fin 4) : logPrimitive m j 1=0 := by
  have h:=logPrimitive_reflect m j 0
  simpa only [sub_zero,logPrimitive_zero] using h

private theorem logPrimitive_zero_outside (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s≤0 ∨ 1≤s) :
    logPrimitive m j s=0 := by
  rcases hs with hs|hs
  · have he : EqOn (logVelocity m j) (fun _=>(0:ℂ)) (uIcc (0:ℝ) s) := by
      intro r hr
      rw [uIcc_of_ge hs] at hr
      exact logVelocity_zero_outside m j (Or.inl hr.2)
    simpa only [logPrimitive,intervalIntegral.integral_zero] using intervalIntegral.integral_congr he
  · have he : EqOn (logVelocity m j) (fun _=>(0:ℂ)) (uIcc (1:ℝ) s) := by
      intro r hr
      rw [uIcc_of_le hs] at hr
      exact logVelocity_zero_outside m j (Or.inr hr.1)
    have hz : (∫ r in (1:ℝ)..s,logVelocity m j r)=0 := by
      simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_congr he
    unfold logPrimitive
    rw [←intervalIntegral.integral_add_adjacent_intervals
      ((logVelocity_smooth m j).continuous.intervalIntegrable 0 1)
      ((logVelocity_smooth m j).continuous.intervalIntegrable 1 s),hz,
      show (∫ r in (0:ℝ)..1,logVelocity m j r)=0 from logPrimitive_one m j,add_zero]

private def ratio (m : ℕ) (j : Fin 4) (s : ℝ) : ℂ := symmetricSecant m j 1 s/symmetricSecant m j 0 s

private theorem ratio_smoothAt (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    ContDiffAt ℝ ∞ (ratio m j) s := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (symmetricSecant_smooth m j 1).contDiffAt.mul
    ((symmetricSecant_smooth m j 0).contDiffAt.inv (symmetricSecant_ne_zero m j 0 hs))

private theorem ratio_hasDerivAt (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    HasDerivAt (ratio m j)
      ((deriv (symmetricSecant m j 1) s*symmetricSecant m j 0 s-
        symmetricSecant m j 1 s*deriv (symmetricSecant m j 0) s)/symmetricSecant m j 0 s^2) s :=
  ((symmetricSecant_smooth m j 1).differentiable (by simp) s).hasDerivAt.div
    (((symmetricSecant_smooth m j 0).differentiable (by simp) s).hasDerivAt) (symmetricSecant_ne_zero m j 0 hs)

private theorem ratio_zero (m : ℕ) (j : Fin 4) : ratio m j 0=1 := by
  have he:=secants_eqOn_left m j (show (0:ℝ)∈Icc (-boxSideCollar m j) 0 from ⟨by linarith [boxSideCollar_pos m j],le_rfl⟩)
  have hn:=symmetricSecant_ne_zero m j 0 (domain_of_core m j (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1))
  unfold ratio
  rw [he,div_self hn]

private theorem exp_logPrimitive (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    Complex.exp (logPrimitive m j s)=ratio m j s := by
  have hd : ∀r∈secantDomain m j,
      HasDerivAt (fun t=>ratio m j t*Complex.exp (-logPrimitive m j t)) 0 r := by
    intro r hr
    have hq:=ratio_hasDerivAt m j hr
    have hl:=(logPrimitive_hasDerivAt m j r).neg.cexp
    have hv:=hq.mul hl
    have hcoeff :
        ((deriv (symmetricSecant m j 1) r*symmetricSecant m j 0 r-
          symmetricSecant m j 1 r*deriv (symmetricSecant m j 0) r)/symmetricSecant m j 0 r^2)*Complex.exp (-logPrimitive m j r)+
          ratio m j r*(Complex.exp (-logPrimitive m j r)*(-logVelocity m j r))=0 := by
      rw [logVelocity_eq_raw m j hr]
      unfold ratio rawLogVelocity
      field_simp [symmetricSecant_ne_zero m j 0 hr,symmetricSecant_ne_zero m j 1 hr]
      ring
    change HasDerivAt (fun t=>ratio m j t*Complex.exp (-logPrimitive m j t))
      (((deriv (symmetricSecant m j 1) r*symmetricSecant m j 0 r-
        symmetricSecant m j 1 r*deriv (symmetricSecant m j 0) r)/symmetricSecant m j 0 r^2)*Complex.exp (-logPrimitive m j r)+
          ratio m j r*(Complex.exp (-logPrimitive m j r)*(-logVelocity m j r))) r at hv
    rw [hcoeff] at hv
    exact hv
  have he:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr=>(hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(hd r hr).deriv) hs (domain_of_core m j (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1))
  simp only [ratio_zero,logPrimitive_zero,neg_zero,Complex.exp_zero,mul_one] at he
  have hg : Complex.exp (-logPrimitive m j s)*Complex.exp (logPrimitive m j s)=1 := by
    rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  have h:=congrArg (fun z:ℂ=>z*Complex.exp (logPrimitive m j s)) he
  simpa only [mul_assoc,hg,mul_one,one_mul] using h.symm

def interpolatedSecant (m : ℕ) (j : Fin 4) (u s : ℝ) : ℂ :=
  symmetricSecant m j 0 s*Complex.exp ((u:ℂ)*logPrimitive m j s)

theorem interpolatedSecant_joint_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (fun q:ℝ×ℝ=>interpolatedSecant m j q.1 q.2) :=
  ((symmetricSecant_smooth m j 0).comp contDiff_snd).mul
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul ((logPrimitive_smooth m j).comp contDiff_snd)).cexp)

theorem interpolatedSecant_ne_zero (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ} (hs : s∈secantDomain m j) :
    interpolatedSecant m j u s≠0 := mul_ne_zero (symmetricSecant_ne_zero m j 0 hs) (Complex.exp_ne_zero _)

theorem interpolatedSecant_reflect (m : ℕ) (j : Fin 4) (u s : ℝ) :
    interpolatedSecant m j u (1-s)=interpolatedSecant m j u s := by
  unfold interpolatedSecant
  rw [symmetricSecant_reflect,logPrimitive_reflect]

theorem interpolatedSecant_zero (m : ℕ) (j : Fin 4) (s : ℝ) :
    interpolatedSecant m j 0 s=symmetricSecant m j 0 s := by simp [interpolatedSecant]

theorem interpolatedSecant_one (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    interpolatedSecant m j 1 s=symmetricSecant m j 1 s := by
  simp only [interpolatedSecant,Complex.ofReal_one,one_mul,exp_logPrimitive m j hs,ratio]
  field_simp [symmetricSecant_ne_zero m j 0 hs]

private def centre (m : ℕ) (j : Fin 4) (b : Fin 2) (s : ℝ) : ℂ :=
  (1/2:ℂ)*(planeCurve m j b s+planeCurve m j b (1-s))

private theorem centre_smooth (m : ℕ) (j : Fin 4) (b : Fin 2) : ContDiff ℝ ∞ (centre m j b) :=
  contDiff_const.mul ((planeCurve_smooth m j b).add
    ((planeCurve_smooth m j b).comp (contDiff_const.sub contDiff_id)))

private theorem centre_reflect (m : ℕ) (j : Fin 4) (b : Fin 2) (s : ℝ) :
    centre m j b (1-s)=centre m j b s := by
  simp only [centre,show 1-(1-s)=s by ring]
  ring

private theorem centre_reconstruct (m : ℕ) (j : Fin 4) (b : Fin 2) (s : ℝ) :
    centre m j b s+((s-1/2:ℝ):ℂ)*symmetricSecant m j b s=planeCurve m j b s := by
  have h:=symmetricSecant_difference m j b s
  unfold centre
  push_cast at h ⊢
  linear_combination (1/2:ℂ)*h

private def rawPlane (m : ℕ) (j : Fin 4) (u s : ℝ) : ℂ :=
  ((1-u:ℝ):ℂ)*centre m j 0 s+(u:ℂ)*centre m j 1 s+
    ((s-1/2:ℝ):ℂ)*interpolatedSecant m j u s

private theorem rawPlane_joint_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (fun q:ℝ×ℝ=>rawPlane m j q.1 q.2) :=
  (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      ((centre_smooth m j 0).comp contDiff_snd)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul ((centre_smooth m j 1).comp contDiff_snd))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul
        (interpolatedSecant_joint_smooth m j))

private theorem rawPlane_zero (m : ℕ) (j : Fin 4) (s : ℝ) :
    rawPlane m j 0 s=planeCurve m j 0 s := by
  simpa only [rawPlane,sub_zero,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,
    add_zero,interpolatedSecant_zero] using centre_reconstruct m j 0 s

private theorem rawPlane_one (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈secantDomain m j) :
    rawPlane m j 1 s=planeCurve m j 1 s := by
  simpa only [rawPlane,sub_self,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,
    zero_add,interpolatedSecant_one m j hs] using centre_reconstruct m j 1 s

private theorem planeCurve_eq_left (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) : planeCurve m j 1 s=planeCurve m j 0 s := by
  rw [planeCurve_left_value m j 1 hs,planeCurve_left_value m j 0 hs]

private theorem planeCurve_eq_right (m : ℕ) (j : Fin 4) {s : ℝ}
    (hs : s∈Icc 1 (1+boxSideCollar m j)) : planeCurve m j 1 s=planeCurve m j 0 s := by
  rw [planeCurve_right_value m j 1 hs,planeCurve_right_value m j 0 hs]

private theorem rawPlane_left (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ}
    (hs : s∈Icc (-boxSideCollar m j) 0) : rawPlane m j u s=planeCurve m j 0 s := by
  have ht : 1-s∈Icc 1 (1+boxSideCollar m j) := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hc : centre m j 1 s=centre m j 0 s := by
    simp only [centre,planeCurve_eq_left m j hs,planeCurve_eq_right m j ht]
  have ha : interpolatedSecant m j u s=symmetricSecant m j 0 s := by
    simp only [interpolatedSecant,logPrimitive_zero_outside m j (Or.inl hs.2),mul_zero,Complex.exp_zero,mul_one]
  unfold rawPlane
  rw [hc,ha]
  have he:=centre_reconstruct m j 0 s
  push_cast at he ⊢
  linear_combination he

private theorem rawPlane_right (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ}
    (hs : s∈Icc 1 (1+boxSideCollar m j)) : rawPlane m j u s=planeCurve m j 0 s := by
  have ht : 1-s∈Icc (-boxSideCollar m j) 0 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hc : centre m j 1 s=centre m j 0 s := by
    simp only [centre,planeCurve_eq_right m j hs,planeCurve_eq_left m j ht]
  have ha : interpolatedSecant m j u s=symmetricSecant m j 0 s := by
    simp only [interpolatedSecant,logPrimitive_zero_outside m j (Or.inr hs.1),mul_zero,Complex.exp_zero,mul_one]
  unfold rawPlane
  rw [hc,ha]
  have he:=centre_reconstruct m j 0 s
  push_cast at he ⊢
  linear_combination he

def plane (m : ℕ) (j : Fin 4) (u s : ℝ) : ℂ :=
  if s∈Icc (0:ℝ) 1 then rawPlane m j u s else planeCurve m j 0 s

private theorem plane_eq_raw (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ} (hs : s∈secantDomain m j) :
    plane m j u s=rawPlane m j u s := by
  by_cases hc : s∈Icc (0:ℝ) 1
  · exact ite_eq_left hc
  · rw [plane,ite_eq_right hc]
    by_cases h0 : s≤0
    · exact (rawPlane_left m j u ⟨hs.1.le,h0⟩).symm
    · have h1 : 1≤s := by by_contra h;exact hc ⟨(not_le.mp h0).le,(not_le.mp h).le⟩
      exact (rawPlane_right m j u ⟨h1,hs.2.le⟩).symm

theorem plane_joint_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (fun q:ℝ×ℝ=>plane m j q.1 q.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hc : q.2∈Icc (0:ℝ) 1
  · apply (rawPlane_joint_smooth m j).contDiffAt.congr_of_eventuallyEq
    have ho : IsOpen {r:ℝ×ℝ|r.2∈secantDomain m j} := isOpen_Ioo.preimage continuous_snd
    filter_upwards [ho.mem_nhds (domain_of_core m j hc)] with r hr
    exact plane_eq_raw m j r.1 hr
  · apply ((planeCurve_smooth m j 0).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq
    have ho : IsOpen {r:ℝ×ℝ|r.2∉Icc (0:ℝ) 1} := (isClosed_Icc.preimage continuous_snd).isOpen_compl
    filter_upwards [ho.mem_nhds hc] with r hr
    exact ite_eq_right hr

theorem plane_zero (m : ℕ) (j : Fin 4) (s : ℝ) : plane m j 0 s=planeCurve m j 0 s := by
  by_cases hc : s∈Icc (0:ℝ) 1
  · rw [plane,ite_eq_left hc,rawPlane_zero]
  · exact ite_eq_right hc

theorem plane_one_on_boxSide (m : ℕ) (j : Fin 4) :
    EqOn (plane m j 1) (planeCurve m j 1) (Icc (-boxSideCollar m j) (1+boxSideCollar m j)) := by
  intro s hs
  by_cases hc : s∈Icc (0:ℝ) 1
  · rw [plane,ite_eq_left hc,rawPlane_one m j (domain_of_core m j hc)]
  · rw [plane,ite_eq_right hc]
    by_cases h0 : s≤0
    · exact (planeCurve_eq_left m j ⟨hs.1,h0⟩).symm
    · have h1 : 1≤s := by by_contra h;exact hc ⟨(not_le.mp h0).le,(not_le.mp h).le⟩
      exact (planeCurve_eq_right m j ⟨h1,hs.2⟩).symm

theorem plane_outside (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ} (hs : s≤0 ∨ 1≤s) :
    plane m j u s=planeCurve m j 0 s := by
  by_cases hc : s∈Icc (0:ℝ) 1
  · rw [plane,ite_eq_left hc]
    rcases hs with h0|h1
    · exact rawPlane_left m j u ⟨by linarith [boxSideCollar_pos m j,hc.1],h0⟩
    · exact rawPlane_right m j u ⟨h1,by linarith [boxSideCollar_pos m j,hc.2]⟩
  · exact ite_eq_right hc

theorem plane_reflected_difference (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ} (hs : s∈secantDomain m j) :
    plane m j u s-plane m j u (1-s)=((2*s-1:ℝ):ℂ)*interpolatedSecant m j u s := by
  rw [plane_eq_raw m j u hs,plane_eq_raw m j u (domain_reflect m j hs)]
  simp only [rawPlane,centre_reflect,interpolatedSecant_reflect]
  push_cast
  ring

private theorem centre_midpoint_deriv (m : ℕ) (j : Fin 4) (b : Fin 2) :
    HasDerivAt (centre m j b) 0 (1/2) := by
  have h:=(centre_smooth m j b).differentiable (by simp) (1/2)
  have hr:=((centre_smooth m j b).differentiable (by simp) (1-(1/2:ℝ))).hasDerivAt.scomp
    (1/2) ((hasDerivAt_id (1/2:ℝ)).const_sub (1:ℝ))
  have he : (fun r=>centre m j b (1-r))=centre m j b := funext (centre_reflect m j b)
  change HasDerivAt (fun r=>centre m j b (1-r)) ((-1:ℝ) • deriv (centre m j b) (1-(1/2))) (1/2) at hr
  rw [he] at hr
  have hv:=hr.unique h.hasDerivAt
  norm_num only [show (1-(1/2):ℝ)=1/2 by norm_num,neg_one_smul] at hv
  have hz : deriv (centre m j b) (1/2)=0 := by linear_combination -(1/2:ℂ)*hv
  simpa only [hz] using h.hasDerivAt

theorem plane_midpoint_hasDerivAt (m : ℕ) (j : Fin 4) (u : ℝ) :
    HasDerivAt (plane m j u) (interpolatedSecant m j u (1/2)) (1/2) := by
  have ha : ContDiff ℝ ∞ (fun s : ℝ=>interpolatedSecant m j u s) := by
    change ContDiff ℝ ∞ ((fun q:ℝ×ℝ=>interpolatedSecant m j q.1 q.2) ∘ (fun s:ℝ=>(u,s)))
    apply (interpolatedSecant_joint_smooth m j).comp
    exact (show ContDiff ℝ ∞ (fun _ : ℝ=>u) from contDiff_const).prodMk contDiff_id
  have h := ((centre_midpoint_deriv m j 0).const_mul ((1-u:ℝ):ℂ)).add
    ((centre_midpoint_deriv m j 1).const_mul (u:ℂ))
  have hs:=((hasDerivAt_id (1/2:ℝ)).sub_const (1/2:ℝ)).ofReal_comp
  have hd := h.add (hs.mul ((ha.differentiable (by simp) (1/2)).hasDerivAt))
  change HasDerivAt (fun s=>rawPlane m j u s)
    ((((1-u:ℝ):ℂ)*0+(u:ℂ)*0)+((1:ℂ)*interpolatedSecant m j u (1/2)+
      (((1/2:ℝ)-1/2:ℝ):ℂ)*deriv (fun s:ℝ=>interpolatedSecant m j u s) (1/2))) (1/2) at hd
  have hc : HasDerivAt (fun s=>rawPlane m j u s) (interpolatedSecant m j u (1/2)) (1/2) := by
    simpa only [rawPlane,id_eq,Pi.add_apply,Pi.mul_apply,Complex.ofReal_one,mul_zero,zero_add,zero_mul,add_zero,
      sub_self,Complex.ofReal_zero,one_mul] using hd
  apply hc.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (domain_of_core m j (by norm_num : (1/2:ℝ)∈Icc (0:ℝ) 1))] with r hr
  exact plane_eq_raw m j u hr

def bump (s : ℝ) : ℝ := expNegInvGlue s*expNegInvGlue (1-s)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_zero_outside {s : ℝ} (hs : s≤0 ∨ 1≤s) : bump s=0 := by
  rcases hs with hs|hs
  · simp only [bump,expNegInvGlue.zero_of_nonpos hs,zero_mul]
  · simp only [bump,expNegInvGlue.zero_of_nonpos (by linarith : 1-s≤0),mul_zero]

theorem bump_pos {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : 0<bump s :=
  mul_pos (expNegInvGlue.pos_of_pos hs.1) (expNegInvGlue.pos_of_pos (by linarith [hs.2]))

theorem bump_reflect (s : ℝ) : bump (1-s)=bump s := by
  simp only [bump,show 1-(1-s)=s by ring,mul_comm]

private theorem glue_hasDerivAt (s : ℝ) :
    HasDerivAt expNegInvGlue (expNegInvGlue s/s^2) s := by
  simpa only [Polynomial.eval_one,one_mul,Polynomial.derivative_one,sub_zero,
    Polynomial.eval_pow,Polynomial.eval_X,inv_pow,div_eq_mul_inv,mul_comm,mul_one]
    using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1:Polynomial ℝ) s

theorem bump_hasDerivAt {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivAt bump (bump s*(1-2*s)/(s^2*(1-s)^2)) s := by
  have h:=(glue_hasDerivAt s).mul ((glue_hasDerivAt (1-s)).scomp s
    ((hasDerivAt_id s).const_sub (1:ℝ)))
  change HasDerivAt bump
    (expNegInvGlue s/s^2*expNegInvGlue (1-s)+expNegInvGlue s*((-1:ℝ)*(expNegInvGlue (1-s)/(1-s)^2))) s at h
  have he : expNegInvGlue s/s^2*expNegInvGlue (1-s)+expNegInvGlue s*((-1:ℝ)*(expNegInvGlue (1-s)/(1-s)^2))=
      bump s*(1-2*s)/(s^2*(1-s)^2) := by
    unfold bump
    field_simp [ne_of_gt hs.1,ne_of_gt (sub_pos.mpr hs.2)]
    ring
  rw [he] at h
  exact h

theorem bump_deriv_eq_zero_iff {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : deriv bump s=0 ↔ s=1/2 := by
  rw [(bump_hasDerivAt hs).deriv,div_eq_zero_iff]
  have hd : s^2*(1-s)^2≠0 := mul_ne_zero (pow_ne_zero _ (ne_of_gt hs.1))
    (pow_ne_zero _ (ne_of_gt (sub_pos.mpr hs.2)))
  simp only [hd,or_false,mul_eq_zero,(bump_pos hs).ne',false_or]
  constructor <;> intro h <;> linarith

private theorem bump_strictMono_left : StrictMonoOn bump (Icc (0:ℝ) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) (1/2)) bump_smooth.continuous.continuousOn
  intro s hs
  rw [interior_Icc] at hs
  have hc : s∈Ioo (0:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
  rw [(bump_hasDerivAt hc).deriv]
  exact div_pos (mul_pos (bump_pos hc) (by linarith [hs.2]))
    (mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (by linarith [hc.2])))

theorem bump_fibre_iff {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    bump s=bump t ↔ s=t ∨ s+t=1 := by
  constructor
  · intro h
    by_cases hs2 : s≤1/2 <;> by_cases ht2 : t≤1/2
    · exact Or.inl (bump_strictMono_left.injOn ⟨hs.1,hs2⟩ ⟨ht.1,ht2⟩ h)
    · have he : s=1-t := bump_strictMono_left.injOn ⟨hs.1,hs2⟩
        ⟨by linarith [ht.2],by linarith [not_le.mp ht2]⟩ (by rw [bump_reflect];exact h)
      exact Or.inr (by linarith)
    · have he : 1-s=t := bump_strictMono_left.injOn
        ⟨by linarith [hs.2],by linarith [not_le.mp hs2]⟩ ⟨ht.1,ht2⟩ (by rw [bump_reflect];exact h)
      exact Or.inr (by linarith)
    · have he : 1-s=1-t := bump_strictMono_left.injOn
        ⟨by linarith [hs.2],by linarith [not_le.mp hs2]⟩
        ⟨by linarith [ht.2],by linarith [not_le.mp ht2]⟩ (by simpa only [bump_reflect] using h)
      exact Or.inl (by linarith)
  · rintro (h|h)
    · exact congrArg bump h
    · have he : t=1-s := by linarith
      rw [he,bump_reflect]

private theorem iteratedDeriv_eqOn_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ→E} {a b : ℝ} (hab : a<b) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Icc a b)) (n : ℕ) : EqOn (iteratedDeriv n f) (iteratedDeriv n g) (Icc a b) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using heq
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    apply deriv_eq_on_closed hab _ _ ih ht
    · simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv n
    · simpa only [iteratedDeriv_eq_iterate] using hg.iterate_deriv n

private theorem iteratedDeriv_zero_function {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : iteratedDeriv n (fun _ : ℝ=>(0:E))=fun _=>0 := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih => rw [iteratedDeriv_succ,ih];ext s;exact deriv_const s (0:E)

theorem bump_endpoint_iteratedDeriv (n : ℕ) (e : Fin 2) : iteratedDeriv n bump (e.val:ℝ)=0 := by
  fin_cases e
  · norm_num only [Fin.val_mk,Nat.cast_zero]
    have h:=iteratedDeriv_eqOn_closed (by norm_num : (-1:ℝ)<0) bump_smooth contDiff_const
      (fun s (hs:s∈Icc (-1:ℝ) 0)=>bump_zero_outside (Or.inl hs.2)) n (by norm_num : (0:ℝ)∈Icc (-1:ℝ) 0)
    simpa only [iteratedDeriv_zero_function] using h
  · norm_num only [Fin.val_mk,Nat.cast_one]
    have h:=iteratedDeriv_eqOn_closed (by norm_num : (1:ℝ)<2) bump_smooth contDiff_const
      (fun s (hs:s∈Icc (1:ℝ) 2)=>bump_zero_outside (Or.inr hs.1)) n (by norm_num : (1:ℝ)∈Icc (1:ℝ) 2)
    simpa only [iteratedDeriv_zero_function] using h

def liftedArc (m : ℕ) (j : Fin 4) (u H s : ℝ) : R3 :=
  gamma0 m j s+![(plane m j u s-planeCurve m j 0 s).re,
    (plane m j u s-planeCurve m j 0 s).im,H*bump s]

theorem liftedArc_joint_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (fun q:(ℝ×ℝ)×ℝ=>liftedArc m j q.1.1 q.1.2 q.2) := by
  apply ((gamma0_smooth m j).comp contDiff_snd).add
  have hc : ContDiff ℝ ∞ (fun q:(ℝ×ℝ)×ℝ=>plane m j q.1.1 q.2-planeCurve m j 0 q.2) :=
    ((plane_joint_smooth m j).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      ((planeCurve_smooth m j 0).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hc
  · exact Complex.imCLM.contDiff.comp hc
  · exact (contDiff_snd.comp contDiff_fst).mul (bump_smooth.comp contDiff_snd)

private theorem liftedArc_smooth (m : ℕ) (j : Fin 4) (u H : ℝ) : ContDiff ℝ ∞ (liftedArc m j u H) := by
  change ContDiff ℝ ∞ ((fun q:(ℝ×ℝ)×ℝ=>liftedArc m j q.1.1 q.1.2 q.2) ∘ (fun s:ℝ=>((u,H),s)))
  apply (liftedArc_joint_smooth m j).comp
  exact (show ContDiff ℝ ∞ (fun _ : ℝ=>(u,H)) from contDiff_const).prodMk contDiff_id

private theorem plane_smooth (m : ℕ) (j : Fin 4) (u : ℝ) : ContDiff ℝ ∞ (plane m j u) := by
  change ContDiff ℝ ∞ ((fun q:ℝ×ℝ=>plane m j q.1 q.2) ∘ (fun s:ℝ=>(u,s)))
  apply (plane_joint_smooth m j).comp
  exact (show ContDiff ℝ ∞ (fun _ : ℝ=>u) from contDiff_const).prodMk contDiff_id

theorem liftedArc_on_core (m : ℕ) (j : Fin 4) (u H : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    liftedArc m j u H s=![Complex.re (plane m j u s),Complex.im (plane m j u s),H*bump s] := by
  ext i
  fin_cases i
  · simp [liftedArc,planeCurve,Complex.sub_re,complexPoint_re]
  · simp [liftedArc,planeCurve,Complex.sub_im,complexPoint_im]
  · simp [liftedArc,gamma0_height_zero m j hs]

theorem liftedArc_outside (m : ℕ) (j : Fin 4) (u H : ℝ) {s : ℝ} (hs : s≤0 ∨ 1≤s) :
    liftedArc m j u H s=gamma0 m j s := by
  ext i
  fin_cases i <;> simp [liftedArc,plane_outside m j u hs,bump_zero_outside hs]

theorem liftedArc_zero_zero (m : ℕ) (j : Fin 4) (s : ℝ) : liftedArc m j 0 0 s=gamma0 m j s := by
  ext i
  fin_cases i <;> simp [liftedArc,plane_zero]

theorem liftedArc_one_zero_on_boxSide (m : ℕ) (j : Fin 4) :
    EqOn (liftedArc m j 1 0) (gamma1 m j) (Icc (-boxSideCollar m j) (1+boxSideCollar m j)) := by
  intro s hs
  by_cases hc : s∈Icc (0:ℝ) 1
  · rw [liftedArc_on_core m j 1 0 hc,plane_one_on_boxSide m j hs]
    ext i
    fin_cases i
    · simp [planeCurve,complexPoint_re]
    · simp [planeCurve,complexPoint_im]
    · simp [gamma1_height_zero m j hc]
  · have hout : s≤0 ∨ 1≤s := by
      by_cases h0 : s≤0
      · exact Or.inl h0
      · exact Or.inr (le_of_not_gt fun h1=>hc ⟨(not_le.mp h0).le,h1.le⟩)
    rw [liftedArc_outside m j 1 0 hout]
    rcases hout with h0|h1
    · exact gamma_boxSide_left m j ⟨hs.1,h0⟩
    · exact gamma_boxSide_right m j ⟨h1,hs.2⟩

theorem liftedArc_endpoint_iteratedDeriv (m : ℕ) (j : Fin 4) (u H : ℝ) (n : ℕ) (e : Fin 2) :
    iteratedDeriv n (liftedArc m j u H) (e.val:ℝ)=iteratedDeriv n (gamma0 m j) (e.val:ℝ) := by
  fin_cases e
  · norm_num only [Fin.val_mk,Nat.cast_zero]
    exact iteratedDeriv_eqOn_closed (by norm_num : (-1:ℝ)<0) (liftedArc_smooth m j u H) (gamma0_smooth m j)
      (fun s (hs:s∈Icc (-1:ℝ) 0)=>liftedArc_outside m j u H (Or.inl hs.2)) n (by norm_num)
  · norm_num only [Fin.val_mk,Nat.cast_one]
    exact iteratedDeriv_eqOn_closed (by norm_num : (1:ℝ)<2) (liftedArc_smooth m j u H) (gamma0_smooth m j)
      (fun s (hs:s∈Icc (1:ℝ) 2)=>liftedArc_outside m j u H (Or.inr hs.1)) n (by norm_num)

theorem liftedArc_endpoints (m : ℕ) (j : Fin 4) (u H : ℝ) :
    (liftedArc m j u H 0,liftedArc m j u H 1)=(initialPoint j,terminalPoint j) := by
  rw [liftedArc_outside m j u H (Or.inl le_rfl),liftedArc_outside m j u H (Or.inr le_rfl),gamma0_zero,gamma0_one]

private theorem lifted_complex_core (m : ℕ) (j : Fin 4) (u H : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    complexPoint (liftedArc m j u H s)=plane m j u s := by
  rw [liftedArc_on_core m j u H hs]
  apply Complex.ext <;> simp [complexPoint]

theorem liftedArc_injOn (m : ℕ) (j : Fin 4) {u H : ℝ} (hc : H≠0 ∨ u=0 ∨ u=1) :
    InjOn (liftedArc m j u H) (Icc (0:ℝ) 1) := by
  intro s hs t ht he
  have hp : plane m j u s=plane m j u t := by
    simpa only [lifted_complex_core m j u H hs,lifted_complex_core m j u H ht]
      using congrArg complexPoint he
  rcases hc with hn|hu|hu
  · have hz := congrFun he (2:Fin 3)
    rw [liftedArc_on_core m j u H hs,liftedArc_on_core m j u H ht] at hz
    change H*bump s=H*bump t at hz
    have hb : bump s=bump t := mul_left_cancel₀ hn hz
    rcases (bump_fibre_iff hs ht).mp hb with heq|href
    · exact heq
    · have het : t=1-s := by linarith
      rw [het] at hp
      have hdiff:=plane_reflected_difference m j u (domain_of_core m j hs)
      rw [hp,sub_self] at hdiff
      have hzprod:=hdiff.symm
      have hfactor : ((2*s-1:ℝ):ℂ)=0 :=
        (mul_eq_zero.mp hzprod).resolve_right (interpolatedSecant_ne_zero m j u (domain_of_core m j hs))
      have hr := congrArg Complex.re hfactor
      simp only [Complex.ofReal_re,Complex.zero_re] at hr
      linarith
  · subst u
    apply planeCurve_injOn m j 0 hs ht
    simpa only [plane_zero] using hp
  · subst u
    apply planeCurve_injOn m j 1 hs ht
    rw [plane_one_on_boxSide m j ⟨(domain_of_core m j hs).1.le,(domain_of_core m j hs).2.le⟩,
      plane_one_on_boxSide m j ⟨(domain_of_core m j ht).1.le,(domain_of_core m j ht).2.le⟩] at hp
    exact hp

private theorem projected_deriv (f : ℝ→R3) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun r=>projectedPlane (f r)) s=projectedPlane (deriv f s) := by
  have h:=(hf.differentiable (by simp) s).hasDerivAt
  exact (hasDerivAt_pi.mpr fun i:Fin 2=>hasDerivAt_pi.mp h i.castSucc).deriv

private theorem lifted_complex_deriv (m : ℕ) (j : Fin 4) (u H : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    deriv (plane m j u) s=planeToComplex (projectedPlane (deriv (liftedArc m j u H) s)) := by
  rw [←projected_deriv _ (liftedArc_smooth m j u H),←complex_deriv_project _ (liftedArc_smooth m j u H)]
  apply (deriv_eq_on_closed (by norm_num : (0:ℝ)<1)
    (complexPoint_smooth.comp (liftedArc_smooth m j u H)) (plane_smooth m j u)
    (fun _ hr=>lifted_complex_core m j u H hr) hs).symm

private theorem lifted_height_deriv (m : ℕ) (j : Fin 4) (u H : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    deriv (liftedArc m j u H) s 2=H*deriv bump s := by
  have he : EqOn (fun r=>liftedArc m j u H r 2) (fun r=>H*bump r) (Icc (0:ℝ) 1) := by
    intro r hr
    change liftedArc m j u H r 2=H*bump r
    rw [liftedArc_on_core m j u H hr]
    rfl
  have hd:=deriv_eq_on_closed (by norm_num : (0:ℝ)<1)
    (contDiff_pi.mp (liftedArc_smooth m j u H) 2) (contDiff_const.mul bump_smooth) he hs
  have h0:=hasDerivAt_pi.mp (((liftedArc_smooth m j u H).differentiable (by simp) s).hasDerivAt) (2:Fin 3)
  exact (h0.deriv.symm.trans hd).trans
    (((bump_smooth.differentiable (by simp) s).hasDerivAt.const_mul H).deriv)

private theorem plane_one_core_deriv (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    deriv (plane m j 1) s=deriv (planeCurve m j 1) s :=
  deriv_eq_on_closed (by norm_num : (0:ℝ)<1) (plane_smooth m j 1) (planeCurve_smooth m j 1)
    (fun _ hr=>plane_one_on_boxSide m j ⟨(domain_of_core m j hr).1.le,(domain_of_core m j hr).2.le⟩) hs

theorem liftedArc_regular (m : ℕ) (j : Fin 4) {u H : ℝ} (hc : H≠0 ∨ u=0 ∨ u=1) (s : ℝ) :
    deriv (liftedArc m j u H) s≠0 := by
  by_cases hcore : s∈Icc (0:ℝ) 1
  · intro hz
    have hp : deriv (plane m j u) s=0 := by
      rw [lifted_complex_deriv m j u H hcore,hz]
      change planeToComplex (0:Fin 2→ℝ)=0
      exact map_zero _
    rcases hc with hn|hu|hu
    · by_cases hmid : s=1/2
      · subst s
        rw [(plane_midpoint_hasDerivAt m j u).deriv] at hp
        exact interpolatedSecant_ne_zero m j u (domain_of_core m j hcore) hp
      · by_cases h0 : s=0
        · subst s
          have he:=liftedArc_endpoint_iteratedDeriv m j u H 1 (0:Fin 2)
          norm_num only [Fin.val_zero,Nat.cast_zero,iteratedDeriv_one] at he
          exact gamma0_regular m j 0 (he.symm.trans hz)
        · by_cases h1 : s=1
          · subst s
            have he:=liftedArc_endpoint_iteratedDeriv m j u H 1 (1:Fin 2)
            norm_num only [Fin.val_one,Nat.cast_one,iteratedDeriv_one] at he
            exact gamma0_regular m j 1 (he.symm.trans hz)
          · have hi : s∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hcore.1 (Ne.symm h0),lt_of_le_of_ne hcore.2 h1⟩
            have hb : deriv bump s≠0 := mt (bump_deriv_eq_zero_iff hi).mp hmid
            have hheight:=lifted_height_deriv m j u H hcore
            rw [hz] at hheight
            exact mul_ne_zero hn hb hheight.symm
    · subst u
      have he : plane m j 0=planeCurve m j 0 := funext (plane_zero m j)
      rw [he] at hp
      exact planeCurve_regular m j 0 hcore hp
    · subst u
      rw [plane_one_core_deriv m j hcore] at hp
      exact planeCurve_regular m j 1 hcore hp
  · have hout : s<0 ∨ 1<s := by
      by_cases h0 : s<0
      · exact Or.inl h0
      · exact Or.inr (lt_of_not_ge fun h1=>hcore ⟨le_of_not_gt h0,h1⟩)
    have he : liftedArc m j u H =ᶠ[𝓝 s] gamma0 m j := by
      rcases hout with h0|h1
      · filter_upwards [gt_mem_nhds h0] with r hr
        exact liftedArc_outside m j u H (Or.inl hr.le)
      · filter_upwards [lt_mem_nhds h1] with r hr
        exact liftedArc_outside m j u H (Or.inr hr.le)
    rw [he.deriv_eq]
    exact gamma0_regular m j s

end KnotHolonomy.Family.TwoBoxConnectorSecantData
