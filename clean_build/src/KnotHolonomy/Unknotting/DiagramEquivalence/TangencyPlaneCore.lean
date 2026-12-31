import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneChartCore
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencySourceArcs

/-!
# Genuine open spacetime plane cores at actual generic RII events

The whole-plane source neighborhood is proved by the actual scalar unit chart
and genuine branch flattening construction. Its actual joint forward smoothness
and genuine zero-time slice inverse give an actual open spacetime IFT chart.
The joint inverse is constructed; it is never inferred from slice smoothness.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyPlaneCore
open PlanarMovieJets GenericPlanarMovie TangencyBranchNormalForm
open TangencyMoveLocalization TangencySourceArcs PlaneChartCore

/-- Actual GoodTests RII data supply the proved whole-plane source germ of
their actually constructed branch normal form, and the actual central plane
point maps to zero. No plane source guard is assumed as an event certificate. -/
theorem normal_form_of_actual_rii_zero_with_plane_guard {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0) :
    ∃ R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1),
      (∀ᶠ q in 𝓝 ((0,0) : ℝ × Plane), q.2 ∈ (R.plane q.1).source) ∧
      R.plane 0 0 = 0 := by
  have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
  have ht : detPlane (jets H (a,x) 0 1) (jets H (a,x) 1 1) = 0 := congrArg Prod.snd hz
  have hevent : localBranch H a x 0 (0,0) = localBranch H a x 1 (0,0) := by
    have hv : planeFamily H a x.1 (Circle.exp (x.2 0)) =
        planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp hp
    simpa only [localBranch,add_zero] using congrArg (fun z => z-eventPoint H a x) hv
  have hv₀ : ds (localBranch H a x 0) (0,0) ≠ 0 := by
    rw [localBranch_ds hH]
    simpa only [add_zero,jets] using! hg.double_first_velocity_ne_zero x hx hp
  have hv₁ : ds (localBranch H a x 1) (0,0) ≠ 0 := by
    rw [localBranch_ds hH]
    simpa only [add_zero,jets] using! hg.double_second_velocity_ne_zero x hx hp
  have htangent : detPlane (ds (localBranch H a x 0) (0,0))
      (ds (localBranch H a x 1) (0,0)) = 0 := by
    rw [localBranch_ds hH,localBranch_ds hH]
    simpa only [add_zero,jets] using! ht
  obtain ⟨R,hguard⟩ := exists_tangency_branch_normal_form_with_plane_guard
    (localBranch_contDiff hH a x 0) (localBranch_contDiff hH a x 1)
    hevent hv₀ hv₁ htangent (localBranch_detector_surjective hH hg x hx hz)
  have hγzero : localBranch H a x 0 (0,0) = 0 := by simp [localBranch,eventPoint]
  have hRguard : ∀ᶠ q in 𝓝 ((0,0) : ℝ × Plane), q.2 ∈ (R.plane q.1).source := by
    simpa only [hγzero] using hguard
  have hsinvzero : (R.source₀ 0).symm 0 = 0 := by
    simpa only [R.source₀_zero] using (R.source₀ 0).left_inv R.source₀_origin
  have hRzero : R.plane 0 0 = 0 := by
    have hv := R.normal_form.self_of_nhds.2.2.2.2.2.1
    have hvalue : R.plane 0 0 = (0,0) := by
      simpa only [hsinvzero,hγzero,R.common_zero] using hv
    exact hvalue.trans (by ext <;> rfl)
  exact ⟨R,hRguard,hRzero⟩

/-- A proved actual whole-plane source germ is converted into a genuine open
spacetime chart. Only the actual zero-time slice inverse supplies derivative
invertibility. Actual normalized branch identities survive restriction. -/
theorem plane_core_of_normal_form {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hzero₀ : γ₀ (0,0) = 0) (hzero₁ : γ₁ (0,0) = 0)
    (R : BranchNormalForm γ₀ γ₁)
    (hguard : ∀ᶠ q in 𝓝 ((0,0) : ℝ × Plane), q.2 ∈ (R.plane q.1).source)
    (hRzero : R.plane 0 0 = 0) :
    ∃ (g : ℝ × Plane → Source)
      (A : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Source)),
      ContDiff ℝ ∞ g ∧ g (0,0) = 0 ∧
      (∀ q, A q = (q.1,g q)) ∧ (0,0) ∈ A.source ∧ A (0,0) = (0,0) ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ q ∈ A.source, q.2 ∈ (R.plane q.1).source ∧ g q = R.plane q.1 q.2) ∧
      (∀ q ∈ A.target, q.2 ∈ (R.plane q.1).target ∧
        A.symm q = (q.1,(R.plane q.1).symm q.2)) ∧
      ∀ᶠ p in 𝓝 ((0,0) : Source), ∀ i : Fin 2,
        p.2 ∈ R.commonSource.source ∧ p.2 ∈ (branchSource R i p.1).target ∧
        (p.1,branchGerm γ₀ γ₁ i (p.1,(branchSource R i p.1).symm p.2)) ∈ A.source ∧
        A (p.1,branchGerm γ₀ γ₁ i (p.1,(branchSource R i p.1).symm p.2)) =
          (p.1,rawModel R.scale p.1 i (R.commonSource p.2)) := by
  have hsource0 : (0 : Plane) ∈ (R.plane 0).source := hguard.self_of_nhds
  have htarget0 : (0 : Source) ∈ (R.plane 0).target := by
    simpa only [hRzero] using (R.plane 0).map_source hsource0
  have hPi0 : ContDiffAt ℝ ∞ (R.plane 0).symm 0 :=
    (((R.plane_smooth 0).2 0 htarget0).contDiffAt ((R.plane 0).open_target.mem_nhds htarget0))
  obtain ⟨g,A,hg,hg0,hA,hA0,hAs,hAi,hraw,hrawi⟩ := exists_spacetime_core R.plane
    (fun q hq => R.plane_joint q.1 q.2 hq) hguard hPi0 hRzero
  have hA00 : A (0,0) = (0,0) := by rw [hA,hg0]
  have hbranches : ∀ i : Fin 2, ∀ᶠ p in 𝓝 ((0,0) : Source),
      (p.1,branchGerm γ₀ γ₁ i (p.1,(branchSource R i p.1).symm p.2)) ∈ A.source := by
    intro i
    have hi : ContinuousAt (fun p : Source => (branchSource R i p.1).symm p.2) (0,0) := by
      fin_cases i
      · exact R.source₀_inverse_joint.continuousAt
      · exact R.source₁_inverse_joint.continuousAt
    have hiz : (branchSource R i 0).symm 0 = 0 := by
      fin_cases i
      · simpa [branchSource,R.source₀_zero] using (R.source₀ 0).left_inv R.source₀_origin
      · simpa [branchSource,R.source₁_zero] using (R.source₁ 0).left_inv R.source₁_origin
    have hγ : ContDiff ℝ ∞ (branchGerm γ₀ γ₁ i) := by
      fin_cases i
      · exact h₀
      · exact h₁
    have hγz : branchGerm γ₀ γ₁ i (0,0) = 0 := by
      fin_cases i
      · exact hzero₀
      · exact hzero₁
    have hc : ContinuousAt
        (fun p : Source => (p.1,branchGerm γ₀ γ₁ i (p.1,(branchSource R i p.1).symm p.2))) (0,0) :=
      continuousAt_fst.prodMk (hγ.continuous.continuousAt.comp
        (f := fun p : Source => (p.1,(branchSource R i p.1).symm p.2))
        (x := (0,0)) (continuousAt_fst.prodMk hi))
    have htend : Tendsto
        (fun p : Source => (p.1,branchGerm γ₀ γ₁ i (p.1,(branchSource R i p.1).symm p.2)))
        (𝓝 ((0,0) : Source)) (𝓝 ((0,0) : ℝ × Plane)) := by
      simpa only [hiz,hγz] using hc.tendsto
    exact htend.eventually (A.open_source.mem_nhds hA0)
  refine ⟨g,A,hg,hg0,hA,hA0,hA00,hAs,hAi,hraw,hrawi,?_⟩
  filter_upwards [R.normal_form,Filter.eventually_all.mpr hbranches] with p hp hb
  intro i
  refine ⟨hp.1,?_,hb i,?_⟩
  · fin_cases i
    · exact hp.2.1
    · exact hp.2.2.1
  · have hv : R.plane p.1 (branchGerm γ₀ γ₁ i (p.1,(branchSource R i p.1).symm p.2)) =
        rawModel R.scale p.1 i (R.commonSource p.2) := by
      fin_cases i
      · simpa [branchGerm,branchSource,rawModel] using hp.2.2.2.2.2.1
      · simpa [branchGerm,branchSource,rawModel] using hp.2.2.2.2.2.2
    rw [hA]
    exact Prod.ext rfl ((hraw _ (hb i)).2.trans hv)

/-- Actual generic RII events give a genuine time-preserving OPEN spacetime
plane chart with both actual raw directions and actual branch values. The
whole-plane source neighborhood is derived from the actual chart construction. -/
theorem generic_rii_plane_core {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
      (g : ℝ × Plane → Source)
      (A : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Source)),
      ContDiff ℝ ∞ g ∧ g (0,0) = 0 ∧
      (∀ q, A q = (q.1,g q)) ∧ (0,0) ∈ A.source ∧ A (0,0) = (0,0) ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ q ∈ A.source, q.2 ∈ (R.plane q.1).source ∧ g q = R.plane q.1 q.2) ∧
      (∀ q ∈ A.target, q.2 ∈ (R.plane q.1).target ∧
        A.symm q = (q.1,(R.plane q.1).symm q.2)) ∧
      ∀ᶠ p in 𝓝 ((0,0) : Source), ∀ i : Fin 2,
        p.2 ∈ R.commonSource.source ∧ p.2 ∈ (branchSource R i p.1).target ∧
        (p.1,branchGerm (localBranch H a x 0) (localBranch H a x 1) i
          (p.1,(branchSource R i p.1).symm p.2)) ∈ A.source ∧
        A (p.1,branchGerm (localBranch H a x 0) (localBranch H a x 1) i
          (p.1,(branchSource R i p.1).symm p.2)) =
          (p.1,rawModel R.scale p.1 i (R.commonSource p.2)) := by
  obtain ⟨R,hguard,hRzero⟩ := normal_form_of_actual_rii_zero_with_plane_guard hH hg x hx hz
  have hzero₀ : localBranch H a x 0 (0,0) = 0 := by simp [localBranch,eventPoint]
  have hzero₁ : localBranch H a x 1 (0,0) = 0 := by
    have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
    have he : planeFamily H a x.1 (Circle.exp (x.2 0)) =
        planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp hp
    simp [localBranch,eventPoint,he]
  obtain ⟨g,A,hg,hg0,hA,hA0,hA00,hAs,hAi,hraw,hrawi,hbranches⟩ := plane_core_of_normal_form
    (localBranch_contDiff hH a x 0) (localBranch_contDiff hH a x 1) hzero₀ hzero₁ R hguard hRzero
  exact ⟨R,g,A,hg,hg0,hA,hA0,hA00,hAs,hAi,hraw,hrawi,hbranches⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyPlaneCore