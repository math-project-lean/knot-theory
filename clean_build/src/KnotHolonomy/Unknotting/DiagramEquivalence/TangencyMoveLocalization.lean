import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyBranchNormalForm
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieSeparation
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension

/-!
# From actual generic RII events toward fixed local moves

The initial bridge constructs the actual two branch germs from the projected
spatial family. Their source derivatives and three-variable detector are
identified with the existing generic-movie tests by an invertible affine
configuration map. No branch normal form or detector regularity is assumed
separately. Cutoff/collar localization is a distinct subsequent construction.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyMoveLocalization
open PlanarMovieJets GenericPlanarMovie TangencyBranchNormalForm

/-- The actual linear identification of the two branch parameters with an indexed angle configuration. -/
def configurationLinear : Variables ≃L[ℝ] AngleConfig 2 :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.finTwoArrow ℝ ℝ).symm).toContinuousLinearEquiv

/-- Shift time and each source angle by its actual event value. -/
def configurationShift (x : AngleConfig 2) (p : Variables) : AngleConfig 2 :=
  x + configurationLinear p

@[simp] theorem configurationShift_zero (x : AngleConfig 2) : configurationShift x 0 = x := by
  simp [configurationShift]

@[simp] theorem configurationShift_time (x : AngleConfig 2) (p : Variables) :
    (configurationShift x p).1 = x.1 + p.1 := rfl
@[simp] theorem configurationShift_first (x : AngleConfig 2) (p : Variables) :
    (configurationShift x p).2 0 = x.2 0 + p.2.1 := rfl
@[simp] theorem configurationShift_second (x : AngleConfig 2) (p : Variables) :
    (configurationShift x p).2 1 = x.2 1 + p.2.2 := rfl

theorem configurationShift_hasFDerivAt (x : AngleConfig 2) (p : Variables) :
    HasFDerivAt (configurationShift x) configurationLinear.toContinuousLinearMap p := by
  simpa only [zero_add] using! (hasFDerivAt_const x p).add configurationLinear.hasFDerivAt

/-- The common planar point is taken from the actual first branch at the event. -/
def eventPoint (H : Homotopy) (a : Param) (x : AngleConfig 2) : Plane :=
  planeFamily H a x.1 (Circle.exp (x.2 0))

/-- An actual centered branch germ, with actual time and angle shifts. -/
def localBranch (H : Homotopy) (a : Param) (x : AngleConfig 2) (i : Fin 2) (p : Source) : Plane :=
  planeFamily H a (x.1+p.1) (Circle.exp (x.2 i+p.2)) - eventPoint H a x

theorem localBranch_contDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) (i : Fin 2) : ContDiff ℝ ∞ (localBranch H a x i) := by
  have h : ContDiff ℝ ∞ (fun p : Source => planeJet H 0 (a,(x.1+p.1,x.2 i+p.2))) :=
    (planeJet_contDiff hH 0).comp (contDiff_const.prodMk ((contDiff_const.add contDiff_fst).prodMk
      (contDiff_const.add contDiff_snd)))
  exact h.sub contDiff_const

/-- The actual source derivative of a branch germ is the existing actual angular jet. -/
theorem localBranch_ds {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) (i : Fin 2) (p : Source) :
    ds (localBranch H a x i) p = planeJet H 1 (a,(x.1+p.1,x.2 i+p.2)) := by
  have hshift : HasDerivAt (fun s : ℝ => x.2 i+s) 1 p.2 := by
    simpa using (hasDerivAt_id p.2).const_add (x.2 i)
  have h := (planeJet_hasDerivAt hH 0 a (x.1+p.1) (x.2 i+p.2)).scomp_of_eq p.2 hshift rfl
  have hd : HasDerivAt (fun s => localBranch H a x i (p.1,s))
      (planeJet H 1 (a,(x.1+p.1,x.2 i+p.2))) p.2 := by
    simpa only [localBranch,planeJet_zero,Function.comp_def,one_smul] using!
      h.sub_const (eventPoint H a x)
  exact (ds_hasDerivAt (localBranch_contDiff hH a x i) p.1 p.2).unique hd

/-- The literal branch detector is exactly the original movie test in the actual shifted coordinates. -/
theorem localBranch_detector_eq {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) :
    tangencyTest (localBranch H a x 0) (localBranch H a x 1) =
      (fun y : AngleConfig 2 => test riiTest H (a,y)) ∘ configurationShift x := by
  funext p
  apply Prod.ext
  · change (planeFamily H a (x.1+p.1) (Circle.exp (x.2 0+p.2.1)) - eventPoint H a x) -
      (planeFamily H a (x.1+p.1) (Circle.exp (x.2 1+p.2.2)) - eventPoint H a x) =
      planeFamily H a (x.1+p.1) (Circle.exp (x.2 0+p.2.1)) -
        planeFamily H a (x.1+p.1) (Circle.exp (x.2 1+p.2.2))
    abel
  · change detPlane (ds (localBranch H a x 0) (p.1,p.2.1))
      (ds (localBranch H a x 1) (p.1,p.2.2)) = _
    rw [localBranch_ds hH,localBranch_ds hH]
    rfl

/-- The actual generic RII regularity transfers through the invertible affine time/source shift. -/
theorem localBranch_detector_surjective {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0) :
    Surjective (fderiv ℝ (tangencyTest (localBranch H a x 0) (localBranch H a x 1)) (0,0)) := by
  have hf : ContDiff ℝ ∞ (fun y : AngleConfig 2 => test riiTest H (a,y)) :=
    (test_contDiff hH riiTest riiTest_contDiff).comp (contDiff_const.prodMk contDiff_id)
  have hd := (hf.differentiable (by simp) (configurationShift x 0)).hasFDerivAt.comp 0
    (configurationShift_hasFDerivAt x 0)
  rw [configurationShift_zero] at hd
  change Surjective (fderiv ℝ (tangencyTest (localBranch H a x 0) (localBranch H a x 1)) (0 : Variables))
  rw [localBranch_detector_eq hH,hd.fderiv]
  exact (h.rii_regular_at_zero x hx hz).comp configurationLinear.surjective

/-- All actual branch-normal-form inputs are filled from the actual generic movie RII test. -/
theorem normalForm_of_actual_rii_zero {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0) :
    Nonempty (BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) := by
  have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
  have ht : detPlane (jets H (a,x) 0 1) (jets H (a,x) 1 1) = 0 := congrArg Prod.snd hz
  have hevent : localBranch H a x 0 (0,0) = localBranch H a x 1 (0,0) := by
    have hv : planeFamily H a x.1 (Circle.exp (x.2 0)) =
        planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp hp
    simpa only [localBranch,add_zero] using congrArg (fun z => z-eventPoint H a x) hv
  have hv₀ : ds (localBranch H a x 0) (0,0) ≠ 0 := by
    rw [localBranch_ds hH]
    simpa only [add_zero,jets] using! h.double_first_velocity_ne_zero x hx hp
  have hv₁ : ds (localBranch H a x 1) (0,0) ≠ 0 := by
    rw [localBranch_ds hH]
    simpa only [add_zero,jets] using! h.double_second_velocity_ne_zero x hx hp
  have htangent : detPlane (ds (localBranch H a x 0) (0,0))
      (ds (localBranch H a x 1) (0,0)) = 0 := by
    rw [localBranch_ds hH,localBranch_ds hH]
    simpa only [add_zero,jets] using! ht
  exact exists_tangency_branch_normal_form
    (localBranch_contDiff hH a x 0) (localBranch_contDiff hH a x 1)
    hevent hv₀ hv₁ htangent (localBranch_detector_surjective hH h x hx hz)

/-- Actual distinct Circle nodes at a projected tangency admit the constructed local RII branch form. -/
theorem exists_normalForm_at_circle_tangency {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (p q : Circle) (hpq : p ≠ q) (hp : planeFamily H a t p = planeFamily H a t q)
    (hd : detPlane (PlanarMovieSeparation.circleVelocity H a t p)
      (PlanarMovieSeparation.circleVelocity H a t q) = 0) :
    ∃ x : AngleConfig 2, x ∈ domain 2 ∧ x.1 = t ∧ Circle.exp (x.2 0) = p ∧
      Circle.exp (x.2 1) = q ∧
      Nonempty (BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) := by
  obtain ⟨α,hα⟩ := Circle.exp_surjective p
  obtain ⟨β,hβ⟩ := Circle.exp_surjective q
  let x : AngleConfig 2 := (t,![α,β])
  have hx : x ∈ domain 2 := by
    refine ⟨ht,?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hz : test riiTest H (a,x) = 0 := by
    apply Prod.ext
    · change planeFamily H a t (Circle.exp α) - planeFamily H a t (Circle.exp β) = 0
      rw [hα,hβ]
      exact sub_eq_zero.mpr hp
    · change detPlane (planeJet H 1 (a,(t,α))) (planeJet H 1 (a,(t,β))) = 0
      rw [← PlanarMovieSeparation.circleVelocity_exp hH a t α,
        ← PlanarMovieSeparation.circleVelocity_exp hH a t β,hα,hβ]
      exact hd
  exact ⟨x,hx,rfl,hα,hβ,normalForm_of_actual_rii_zero hH h x hx hz⟩

/-- Actual spatial heights at independently varying points of the two shifted branches. -/
def branchHeight (H : Homotopy) (a : Param) (x : AngleConfig 2) (i : Fin 2) (p : Variables) : ℝ :=
  perturb H a (configurationShift x p).1 (Circle.exp ((configurationShift x p).2 i)) 2

@[simp] theorem branchHeight_zero (H : Homotopy) (a : Param) (x : AngleConfig 2) (i : Fin 2) :
    branchHeight H a x i 0 = perturb H a x.1 (Circle.exp (x.2 i)) 2 := by
  simp [branchHeight]

theorem branchHeight_continuousAt {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) (i : Fin 2) : ContinuousAt (branchHeight H a x i) 0 := by
  have hs : ContDiff ℝ ∞ (configurationShift x) := contDiff_const.add configurationLinear.contDiff
  have he : ContDiff ℝ ∞ (fun p : Variables => (configurationShift x p).2 i) := by
    simpa only [Function.comp_def] using!
      ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp hs.snd)
  have hp : ContDiff ℝ ∞ (fun p : Variables =>
      (a,((configurationShift x p).1,(configurationShift x p).2 i))) :=
    contDiff_const.prodMk (hs.fst.prodMk he)
  exact ((ContinuousLinearMap.proj 2 : Space →L[ℝ] ℝ).contDiff.comp
    ((spaceJet_contDiff hH 0).comp hp)).continuous.continuousAt

/-- At an actual projected pair, central spatial injectivity supplies distinct actual heights. -/
theorem branchHeight_zero_injective {H : Homotopy} (a : Param) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hp : pairValue (jets H (a,x)) = 0)
    (hSpatial : Injective (perturb H a x.1)) :
    Injective (fun i => branchHeight H a x i 0) := by
  have he : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp hp
  have hproj : ∀ i j : Fin 2,
      PlanarLift.projection (perturb H a x.1 (Circle.exp (x.2 i))) =
        PlanarLift.projection (perturb H a x.1 (Circle.exp (x.2 j))) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact he
    · exact he.symm
    · rfl
  have hi := CriticalHeightOrder.heights_injective_of_projected_fibre hSpatial
    (fun i => Circle.exp (x.2 i)) hx.2 hproj
  intro i j hij
  apply hi
  simpa only [branchHeight_zero] using hij

/-- The same upper branch persists on a common neighborhood in time and both independent source variables.
No height inequality is assumed: it follows from actual central spatial injectivity. -/
theorem exists_uniform_branch_height_order {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hp : pairValue (jets H (a,x)) = 0) (hSpatial : Injective (perturb H a x.1)) :
    ∃ b : Bool, ∀ᶠ p in 𝓝 (0 : Variables),
      if b then branchHeight H a x 1 p < branchHeight H a x 0 p
      else branchHeight H a x 0 p < branchHeight H a x 1 p := by
  obtain ⟨rank,hrank,hnear⟩ := CriticalHeightOrder.exists_uniform_rank
    (branchHeight H a x) (0 : Variables) (branchHeight_continuousAt hH a x)
    (branchHeight_zero_injective a x hx hp hSpatial)
  have hne : rank 0 ≠ rank 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (rank.injective he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨false,?_⟩
    filter_upwards [hnear] with p hq
    exact (hq 0 1).mpr hlt
  · refine ⟨true,?_⟩
    filter_upwards [hnear] with p hq
    exact (hq 1 0).mpr hgt

/-- On an actual time/source box, both possible RII crossings have the same upper strand.
The booleans are precisely the actual strict height comparisons in both orders. -/
theorem exists_same_upper_strand_near_actual_rii {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hp : pairValue (jets H (a,x)) = 0) (hSpatial : Injective (perturb H a x.1)) :
    ∃ b : Bool, ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, ∀ u ∈ Ioo (-ε) ε, ∀ v ∈ Ioo (-ε) ε,
      decide (branchHeight H a x 0 (t,u,v) > branchHeight H a x 1 (t,u,v)) = b ∧
      decide (branchHeight H a x 1 (t,u,v) > branchHeight H a x 0 (t,u,v)) = !b := by
  classical
  obtain ⟨b,hb⟩ := exists_uniform_branch_height_order hH a x hx hp hSpatial
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨b,ε,hε,?_⟩
  intro t ht u hu v hv
  have hmem : (t,u,v) ∈ Metric.ball (0 : Variables) ε := by
    change (t,u,v) ∈ Metric.ball ((0,(0,0)) : Variables) ε
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    simpa only [Real.dist_eq,sub_zero] using
      max_lt (abs_lt.mpr ht) (max_lt (abs_lt.mpr hu) (abs_lt.mpr hv))
  have hord := hball hmem
  cases b <;> simp_all [not_lt_of_gt]
/-- The ordinary two-branch fold before inserting the fixed source cutoff. -/
def uncutModel (τ : ℝ) (i : Fin 2) (s : ℝ) : Plane :=
  if i = 0 then ![s,0] else ![s,s^2-τ]

theorem uncutModel_contDiff (τ : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (uncutModel τ i) := by
  fin_cases i <;> apply contDiff_pi.mpr <;> intro j <;> fin_cases j
  · exact contDiff_id
  · exact contDiff_const
  · exact contDiff_id
  · exact (contDiff_id.pow 2).sub contDiff_const

/-- This ratio is exactly one wherever its apparent denominator can vanish. -/
def cutoffUnit (τ x : ℝ) : ℝ :=
  1 + τ * (1 - Reidemeister.cutoff x) / (x^2-τ)

theorem cutoffUnit_one {τ x : ℝ} (hx : |x| ≤ 1) : cutoffUnit τ x = 1 := by
  simp [cutoffUnit,Reidemeister.cutoff_one hx]

theorem cutoff_denominator_pos {τ x : ℝ} (hτ : τ ≤ 1/4) (hx : 1 ≤ |x|) : 0 < x^2-τ := by
  have hx2 : (1 : ℝ) ≤ x^2 := by nlinarith [sq_abs x]
  linarith

/-- The apparent quotient defines an actual globally smooth function of the source coordinate. -/
theorem cutoffUnit_contDiff (τ : ℝ) (hτ : τ ≤ 1/4) : ContDiff ℝ ∞ (cutoffUnit τ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : |x| < 1
  · have hn : ∀ᶠ y in 𝓝 x, |y| < 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hx
    have he : cutoffUnit τ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hn] with y hy
      exact cutoffUnit_one hy.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hd : x^2-τ ≠ 0 := (cutoff_denominator_pos hτ (le_of_not_gt hx)).ne'
    exact contDiffAt_const.add
      ((contDiffAt_const.mul (contDiffAt_const.sub Reidemeister.cutoff_smooth.contDiffAt)).div
        ((contDiffAt_id.pow 2).sub contDiffAt_const) hd)

/-- This vertical unit is everywhere strictly positive, so the cutoff insertion preserves plane orientation. -/
theorem cutoffUnit_pos (τ : ℝ) (hτ : τ ≤ 1/4) (x : ℝ) : 0 < cutoffUnit τ x := by
  by_cases hx : |x| ≤ 1
  · rw [cutoffUnit_one hx]
    norm_num
  · have hxge : 1 ≤ |x| := (lt_of_not_ge hx).le
    have hd := cutoff_denominator_pos hτ hxge
    have hx2 : (1 : ℝ) ≤ x^2 := by nlinarith [sq_abs x]
    have hb : τ * Reidemeister.cutoff x ≤ (1/4 : ℝ) := by
      calc
        τ * Reidemeister.cutoff x ≤ (1/4 : ℝ) * Reidemeister.cutoff x :=
          mul_le_mul_of_nonneg_right hτ (Reidemeister.cutoff_nonneg x)
        _ ≤ 1/4 := by nlinarith [Reidemeister.cutoff_le_one x]
    have hn : 0 < x^2-τ*Reidemeister.cutoff x := by linarith
    have he : cutoffUnit τ x = (x^2-τ*Reidemeister.cutoff x)/(x^2-τ) := by
      unfold cutoffUnit
      field_simp [hd.ne']
      ring
    rw [he]
    exact div_pos hn hd

/-- Exact conversion of the whole uncut parabola into the cutoff parabola. -/
theorem cutoffUnit_mul (τ : ℝ) (hτ : τ ≤ 1/4) (x : ℝ) :
    cutoffUnit τ x * (x^2-τ) = x^2-τ*Reidemeister.cutoff x := by
  by_cases hx : |x| ≤ 1
  · simp [cutoffUnit_one hx,Reidemeister.cutoff_one hx]
  · have hd := (cutoff_denominator_pos hτ (lt_of_not_ge hx).le).ne'
    unfold cutoffUnit
    field_simp [hd]
    ring

/-- Linear interpolation through positive vertical units. -/
def verticalWeight (v : ℝ → ℝ) (p : ℝ × Plane) : ℝ :=
  1-p.1+p.1*v (p.2 0)

def verticalForward (v : ℝ → ℝ) (p : ℝ × Plane) : ℝ × Plane :=
  (p.1,![p.2 0,verticalWeight v p * p.2 1])

def verticalInverse (v : ℝ → ℝ) (p : ℝ × Plane) : ℝ × Plane :=
  (p.1,![p.2 0,p.2 1 / verticalWeight v p])

def verticalScale (v : ℝ → ℝ) (z : Plane) : Plane := ![z 0,v (z 0)*z 1]

theorem verticalWeight_contDiff {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (verticalWeight v) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2 0) :=
    (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hv.comp hx))

theorem verticalForward_contDiff {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (verticalForward v) := by
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
  · exact (verticalWeight_contDiff hv).mul
      ((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd)

theorem verticalInverse_contDiffOn {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiffOn ℝ ∞ (verticalInverse v) {p | verticalWeight v p ≠ 0} := by
  apply contDiffOn_fst.prodMk
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact ((ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  · exact ((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn.div
      (verticalWeight_contDiff hv).contDiffOn (fun _ hp => hp)

/-- An explicit genuine local time-preserving plane motion; the inverse is part of the construction. -/
def verticalLocalMap (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :
    OpenPartialHomeomorph (ℝ × Plane) (ℝ × Plane) where
  toFun := verticalForward v
  invFun := verticalInverse v
  source := {p | verticalWeight v p ≠ 0}
  target := {p | verticalWeight v p ≠ 0}
  map_source' := fun _ hp => hp
  map_target' := fun _ hp => hp
  left_inv' := by
    intro p hp
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · rfl
      · change (verticalWeight v p * p.2 1) / verticalWeight v p = p.2 1
        exact mul_div_cancel_left₀ _ hp
  right_inv' := by
    intro p hp
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · rfl
      · change verticalWeight v p * (p.2 1 / verticalWeight v p) = p.2 1
        exact mul_div_cancel₀ _ hp
  open_source := isOpen_ne.preimage (verticalWeight_contDiff hv).continuous
  open_target := isOpen_ne.preimage (verticalWeight_contDiff hv).continuous
  continuousOn_toFun := (verticalForward_contDiff hv).continuous.continuousOn
  continuousOn_invFun := (verticalInverse_contDiffOn hv).continuousOn

theorem verticalWeight_pos {v : ℝ → ℝ} (hv : ∀ x, 0 < v x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Plane) : 0 < verticalWeight v (t,z) := by
  change 0 < 1-t+t*v (z 0)
  by_cases he : t = 1
  · subst t
    simpa using hv (z 0)
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 he
    have hp : 0 ≤ t*v (z 0) := mul_nonneg ht.1 (hv (z 0)).le
    linarith

@[simp] theorem verticalForward_zero (v : ℝ → ℝ) (z : Plane) : (verticalForward v (0,z)).2 = z := by
  ext i
  fin_cases i <;> simp [verticalForward,verticalWeight]

@[simp] theorem verticalForward_one (v : ℝ → ℝ) (z : Plane) :
    (verticalForward v (1,z)).2 = verticalScale v z := by
  ext i
  fin_cases i <;> simp [verticalForward,verticalWeight,verticalScale]

/-- A positive smooth vertical scaling on any actual compact core is realized by a compactly supported plane diffeotopy. -/
theorem exists_compact_verticalScale (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hvpos : ∀ x, 0 < v x)
    (K : Set Plane) (hK : IsCompact K) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ L : Set Plane,
      IsCompact L ∧ (∀ t : unitInterval, ∀ z ∉ L, Φ (t,z) = z) ∧
      ∀ z ∈ K, Φ.final z = verticalScale v z := by
  let A := verticalLocalMap v hv
  have hsource : Icc (0 : ℝ) 1 ×ˢ K ⊆ A.source := by
    intro p hp
    exact (verticalWeight_pos hvpos p.1 hp.1 p.2).ne'
  obtain ⟨Φ,L,hL,hfix,hmove⟩ := LocalMotionExtension.exists_localMotion_diffeotopy
    A (verticalForward_contDiff hv).contDiffOn (verticalInverse_contDiffOn hv)
    (fun _ _ => rfl) K hK hsource
  refine ⟨Φ,L,hL,hfix,?_⟩
  intro z hz
  have h := hmove 1 z hz
  change Φ (1,(verticalForward v (0,z)).2) = (verticalForward v (1,z)).2 at h
  simpa only [verticalForward_zero,verticalForward_one,TauCeti.Diffeotopy.final_apply] using h

/-- The positive unit sends each whole actual uncut branch to the corresponding fixed cutoff template. -/
theorem cutoff_scale_model (τ : ℝ) (hτ : τ ≤ 1/4) (i : Fin 2) (s : ℝ) :
    verticalScale (cutoffUnit τ) (uncutModel τ i s) = Reidemeister.riiTemplate τ i s := by
  fin_cases i <;> ext j <;> fin_cases j
  · rfl
  · simp [verticalScale,uncutModel,Reidemeister.riiTemplate]
  · rfl
  · exact cutoffUnit_mul τ hτ s

/-- An actual compact plane motion inserts the prescribed cutoff on the complete model attachment arcs. -/
theorem exists_cutoff_diffeotopy (τ : ℝ) (hτ : τ ≤ 1/4) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ L : Set Plane,
      IsCompact L ∧ (∀ t : unitInterval, ∀ z ∉ L, Φ (t,z) = z) ∧
      ∀ (i : Fin 2) (s : ℝ), s ∈ Icc (-10 : ℝ) 10 →
        Φ.final (uncutModel τ i s) = Reidemeister.riiTemplate τ i s := by
  let K := (uncutModel τ 0 '' Icc (-10 : ℝ) 10) ∪ (uncutModel τ 1 '' Icc (-10 : ℝ) 10)
  have hK : IsCompact K :=
    (isCompact_Icc.image (uncutModel_contDiff τ 0).continuous).union
      (isCompact_Icc.image (uncutModel_contDiff τ 1).continuous)
  obtain ⟨Φ,L,hL,hfix,hfinal⟩ := exists_compact_verticalScale (cutoffUnit τ)
    (cutoffUnit_contDiff τ hτ) (cutoffUnit_pos τ hτ) K hK
  refine ⟨Φ,L,hL,hfix,?_⟩
  intro i s hs
  have hm : uncutModel τ i s ∈ K := by
    fin_cases i
    · exact Or.inl ⟨s,hs,rfl⟩
    · exact Or.inr ⟨s,hs,rfl⟩
  exact (hfinal _ hm).trans (cutoff_scale_model τ hτ i s)

/-- Select the two actual branch germs without adding any chart hypotheses. -/
def branchGerm (γ₀ γ₁ : Source → Plane) (i : Fin 2) : Source → Plane :=
  if i = 0 then γ₀ else γ₁

/-- Select the actual source chart provided by the constructed branch normal form. -/
def branchSource {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (i : Fin 2) (t : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  if i = 0 then R.source₀ t else R.source₁ t

/-- The actual source point whose common horizontal normal coordinate is `u`. -/
def normalActualParam {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (i : Fin 2) (t u : ℝ) : Source :=
  (t,(branchSource R i t).symm (R.commonSource.symm u))

/-- Spatial dilation of the actual local plane coordinates; no global chart is used. -/
def normalizedActualBranch {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (ρ t : ℝ) (i : Fin 2) (s : ℝ) : Plane :=
  let z := R.plane t (branchGerm γ₀ γ₁ i (normalActualParam R i t (ρ*s)))
  ![z.1/ρ,z.2/ρ^2]

/-- Shrink the genuine normal-form neighborhood so both complete attachment arcs fit inside
its actual source/plane charts. This statement uses inverse charts only where their supplied
local normal-form conditions guarantee membership. -/
theorem exists_normalized_actual_arcs {γ₀ γ₁ : Source → Plane}
    (R : BranchNormalForm γ₀ γ₁) :
    ∃ ρ > 0, ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Icc (-10 : ℝ) 10,
      ∀ i : Fin 2,
        R.commonSource.symm (ρ*s) ∈ (branchSource R i t).target ∧
        branchGerm γ₀ γ₁ i (normalActualParam R i t (ρ*s)) ∈ (R.plane t).source ∧
        normalizedActualBranch R ρ t i s = uncutModel (t/(R.scale*ρ^2)) i s := by
  have htarget : (0 : ℝ) ∈ R.commonSource.target := by
    simpa only [R.common_zero] using R.commonSource.map_source R.common_origin
  have hinvzero : R.commonSource.symm 0 = 0 := by
    simpa only [R.common_zero] using R.commonSource.left_inv R.common_origin
  have hc : ContinuousAt (fun p : Source => (p.1,R.commonSource.symm p.2)) (0,0) :=
    continuousAt_fst.prodMk ((R.commonSource.continuousAt_symm htarget).comp (f := (Prod.snd : Source → ℝ)) (x := (0,0)) continuousAt_snd)
  have htend : Tendsto (fun p : Source => (p.1,R.commonSource.symm p.2))
      (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa only [hinvzero] using hc.tendsto
  have hnear : ∀ᶠ p : Source in 𝓝 (0,0),
      p.2 ∈ R.commonSource.target ∧
      R.commonSource.symm p.2 ∈ (R.source₀ p.1).target ∧
      R.commonSource.symm p.2 ∈ (R.source₁ p.1).target ∧
      γ₀ (p.1,(R.source₀ p.1).symm (R.commonSource.symm p.2)) ∈ (R.plane p.1).source ∧
      γ₁ (p.1,(R.source₁ p.1).symm (R.commonSource.symm p.2)) ∈ (R.plane p.1).source ∧
      R.plane p.1 (γ₀ (p.1,(R.source₀ p.1).symm (R.commonSource.symm p.2))) = (p.2,0) ∧
      R.plane p.1 (γ₁ (p.1,(R.source₁ p.1).symm (R.commonSource.symm p.2))) =
        (p.2,p.2^2-p.1/R.scale) := by
    have htargetnear : ∀ᶠ p : Source in 𝓝 (0,0), p.2 ∈ R.commonSource.target :=
      continuousAt_snd.preimage_mem_nhds (R.commonSource.open_target.mem_nhds htarget)
    filter_upwards [htend.eventually R.normal_form,htargetnear] with p hp hpt
    have he : R.commonSource (R.commonSource.symm p.2) = p.2 :=
      R.commonSource.right_inv hpt
    exact ⟨hpt,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      by simpa only [he] using hp.2.2.2.2.2.1,
      by simpa only [he] using hp.2.2.2.2.2.2⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let ρ : ℝ := ε/20
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ,hρ,ε/2,by positivity,?_⟩
  intro t ht s hs i
  have hsabs : |s| ≤ 10 := abs_le.mpr hs
  have hrhos : |ρ*s| ≤ ε/2 := by
    rw [abs_mul,abs_of_pos hρ]
    calc
      ρ*|s| ≤ ρ*10 := mul_le_mul_of_nonneg_left hsabs hρ.le
      _ = ε/2 := by dsimp [ρ]; ring
  have hm : (t,ρ*s) ∈ Metric.ball ((0,0) : Source) ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [Real.dist_eq,sub_zero]
    exact max_lt ((abs_lt.mpr ht).trans (by linarith)) (lt_of_le_of_lt hrhos (by linarith))
  have hb := hball hm
  fin_cases i
  · refine ⟨hb.2.1,hb.2.2.2.1,?_⟩
    change ![(R.plane t (γ₀ (t,(R.source₀ t).symm (R.commonSource.symm (ρ*s))))).1/ρ,
      (R.plane t (γ₀ (t,(R.source₀ t).symm (R.commonSource.symm (ρ*s))))).2/ρ^2] = _
    rw [hb.2.2.2.2.2.1]
    ext j
    fin_cases j <;> simp [uncutModel,hρ.ne']
  · refine ⟨hb.2.2.1,hb.2.2.2.2.1,?_⟩
    change ![(R.plane t (γ₁ (t,(R.source₁ t).symm (R.commonSource.symm (ρ*s))))).1/ρ,
      (R.plane t (γ₁ (t,(R.source₁ t).symm (R.commonSource.symm (ρ*s))))).2/ρ^2] = _
    rw [hb.2.2.2.2.2.2]
    ext j
    fin_cases j
    · simp [uncutModel,hρ.ne']
    · change ((ρ*s)^2-t/R.scale)/ρ^2 = s^2-t/(R.scale*ρ^2)
      field_simp [hρ.ne',R.scale_ne_zero]

/-- The whole genuine normal-coordinate attachment arcs admit the actually constructed
cutoff-inserting ambient diffeotopy. Circle source arcs and common collars remain separate data. -/
theorem exists_cutoff_diffeotopy_on_actual_arcs {γ₀ γ₁ : Source → Plane}
    (R : BranchNormalForm γ₀ γ₁) :
    ∃ ρ > 0, ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
      ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ L : Set Plane,
        IsCompact L ∧ (∀ u : unitInterval, ∀ z ∉ L, Φ (u,z) = z) ∧
        ∀ (i : Fin 2) (s : ℝ), s ∈ Icc (-10 : ℝ) 10 →
          R.commonSource.symm (ρ*s) ∈ (branchSource R i t).target ∧
          branchGerm γ₀ γ₁ i (normalActualParam R i t (ρ*s)) ∈ (R.plane t).source ∧
          Φ.final (normalizedActualBranch R ρ t i s) =
            Reidemeister.riiTemplate (t/(R.scale*ρ^2)) i s := by
  obtain ⟨ρ,hρ,δ,hδ,hmodel⟩ := exists_normalized_actual_arcs R
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t/(R.scale*ρ^2) < 1/4 :=
    (isOpen_lt (continuous_id.div_const _) continuous_const).mem_nhds (by norm_num)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨ρ,hρ,min δ η,lt_min hδ hη,?_⟩
  intro t ht
  have htδ : t ∈ Ioo (-δ) δ :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have htη : |t| < η := (abs_lt.mpr ht).trans_le (min_le_right _ _)
  have htau : t/(R.scale*ρ^2) ≤ 1/4 :=
    (hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using htη)).le
  obtain ⟨Φ,L,hL,hfix,hfinal⟩ := exists_cutoff_diffeotopy (t/(R.scale*ρ^2)) htau
  refine ⟨Φ,L,hL,hfix,?_⟩
  intro i s hs
  obtain ⟨hsource,hplane,hraw⟩ := hmodel t htδ s hs i
  exact ⟨hsource,hplane,hraw ▸ hfinal i s hs⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyMoveLocalization



