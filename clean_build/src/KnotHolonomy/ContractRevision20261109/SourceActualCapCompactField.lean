import KnotHolonomy.ContractRevision20261109.SourceActualCapGlobalField

/-!
A generated global smooth compactly supported field, tangent to the actual
SOURCE cap, with exact unit radial speed near the entire sphere.  The
regularized reciprocal is zero near zero, so no singular division is hidden
in the global field.  The compact cutoff is one on the whole unit ball.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCompactField
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SeifertRadialPushIn (ballDefiner)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapGlobalField

def collarReciprocal (t : ℝ) : ℝ := Real.smoothTransition (4*t-1) / t

theorem collarReciprocal_contDiff : ContDiff ℝ ∞ collarReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t=0
  · subst t
    have he : collarReciprocal =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ)<1/4)] with u hu
      change u < 1/4 at hu
      rw [collarReciprocal,Real.smoothTransition.zero_of_nonpos (by linarith),zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (Real.smoothTransition.contDiffAt.comp t
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).div contDiffAt_id ht

theorem collarReciprocal_eq_inv (t : ℝ) (ht : 1/2 ≤ t) : collarReciprocal t=t⁻¹ := by
  rw [collarReciprocal,Real.smoothTransition.one_of_one_le (by linarith),one_div]

def capAmbientCutoff (y : E4) : ℝ :=
  1-Real.smoothTransition ((⟪y,y⟫_ℝ-4)/5)

theorem capAmbientCutoff_contDiff : ContDiff ℝ ∞ capAmbientCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const 5))

theorem capAmbientCutoff_eq_one (y : E4) (hy : ‖y‖ ≤ 2) : capAmbientCutoff y=1 := by
  have hsq : ⟪y,y⟫_ℝ ≤ 4 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg y]
  rw [capAmbientCutoff,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem capAmbientCutoff_eq_zero (y : E4) (hy : 3 ≤ ‖y‖) : capAmbientCutoff y=0 := by
  have hsq : 9 ≤ ⟪y,y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg y]
  rw [capAmbientCutoff,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem capAmbientCutoff_hasCompactSupport : HasCompactSupport capAmbientCutoff := by
  apply (isCompact_closedBall (0 : E4) 3).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (capAmbientCutoff_eq_zero y (le_of_lt (lt_of_not_ge h)))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- One actual globally smooth compact field, generated before all analytic parameters. -/
theorem exists_actualCapCompactCollarField :
    ∃ (U : Set E4) (X : E4 → E4), IsOpen U ∧ sphere (0 : E4) 1 ⊆ U ∧
      ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ y ∈ U, fderiv ℝ ballDefiner y (X y) = 1) ∧
      (∀ p : CapSurface x,
        X ((sourceCap x d).map p) ∈ (mvfderiv boundaryModel (sourceCap x d).map p).range) := by
  obtain ⟨W,G,hW,hG,hSphere,hSpeed,hTangent⟩ := exists_actualCapPartitionField x d
  let U : Set E4 := {y | 1/2 < W y} ∩ ball 0 2
  let X : E4 → E4 := fun y => capAmbientCutoff y • (collarReciprocal (W y) • G y)
  have hSmooth : ContDiff ℝ ∞ X :=
    capAmbientCutoff_contDiff.smul ((collarReciprocal_contDiff.comp hW).smul hG)
  refine ⟨U,X,(isOpen_lt continuous_const hW.continuous).inter isOpen_ball,?_,
    hSmooth,capAmbientCutoff_hasCompactSupport.smul_right,?_,?_⟩
  · intro y hy
    have hn : ‖y‖=1 := mem_sphere_zero_iff_norm.mp hy
    exact ⟨by change 1/2 < W y; rw [hSphere y hy]; norm_num,
      by simpa only [mem_ball_zero_iff,hn] using (by norm_num : (1:ℝ)<2)⟩
  · intro y hy
    have hn : ‖y‖≤2 := (mem_ball_zero_iff.mp hy.2).le
    have hwpos : 0 < W y := lt_trans (by norm_num : (0:ℝ)<1/2) hy.1
    change fderiv ℝ ballDefiner y
      (capAmbientCutoff y • (collarReciprocal (W y) • G y))=1
    rw [capAmbientCutoff_eq_one y hn,one_smul,collarReciprocal_eq_inv _ hy.1.le,
      map_smul,hSpeed,smul_eq_mul,inv_mul_cancel₀ hwpos.ne']
  · intro p
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hTangent p))

#print axioms collarReciprocal_contDiff
#print axioms exists_actualCapCompactCollarField
end KnotHolonomy.ContractRevision20261109.SourceActualCapCompactField
