import P015OutgoingFullGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open GC01

/-- Exact derivative of the original ball definer. -/
theorem originalBallDefiner_hasFDerivAt (q : E4) :
    HasFDerivAt ballDefiner ((-2 : ℝ) • innerSL ℝ q) q := by
  have h := (hasFDerivAt_const (1:ℝ) q).sub (HasFDerivAt.inner ℝ (hasFDerivAt_id q) (hasFDerivAt_id q))
  convert h using 1
  · rfl
  · ext v
    simp only [smul_apply,smul_eq_mul,sub_apply,zero_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,fderivInnerCLM_apply,innerSL_apply_apply,id_eq]
    rw [real_inner_comm v q]
    ring

/-- An actual smooth full-rank parameter into the original closed ball has
strictly positive ball-definer speed in its inward halfspace normal slot.
The sign follows from one-sided secants and invertibility. -/
theorem originalBallParameter_normal_positive
    (f : EuclideanHalfSpace 4 → E4) (z : EuclideanHalfSpace 4)
    (hzero : z.val.ofLp 0 = 0) (hnorm : ‖f z‖ = 1)
    (hball : ∀ a, ‖f a‖ ≤ 1)
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z)
    (hsur : Surjective (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z)) :
    0 < ((-2 : ℝ) • innerSL ℝ (f z))
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z normalUnit4) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let D := mfderiv I (𝓡 4) f z
  let L : E4 →L[ℝ] ℝ := ((-2 : ℝ) • innerSL ℝ (f z)).comp D
  have hd := (originalBallDefiner_hasFDerivAt (f z)).hasMFDerivAt.comp z hf.hasMFDerivAt
  have hD : mfderiv I (modelWithCornersSelf ℝ ℝ) (ballDefiner ∘ f) z = L := hd.mfderiv
  have hcone : ∀ v : E4, 0 ≤ v.ofLp 0 → 0 ≤ L v := by
    intro v hv
    have hg := hd.2
    change HasFDerivWithinAt (fun a : E4 => ballDefiner (f (I.symm a))) L (range I) (I z) at hg
    have hr : range I = {a : E4 | 0 ≤ a.ofLp 0} := by
      ext a
      exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩
    rw [hr] at hg
    apply halfspace_differential_nonneg (fun a => ballDefiner (f (I.symm a))) L (I z)
      hzero ?_ ?_ hg v hv
    · rw [I.left_inv]
      simp [ballDefiner,real_inner_self_eq_norm_sq,hnorm]
    · intro a
      rw [ballDefiner,real_inner_self_eq_norm_sq]
      have h := hball (I.symm a)
      have hn := norm_nonneg (f (I.symm a))
      nlinarith
  have hLsur : Surjective L := by
    intro r
    obtain ⟨v,hv⟩ := hsur ((-r/2) • f z)
    refine ⟨v,?_⟩
    change (-2:ℝ) * inner ℝ (f z) (D v) = r
    rw [hv,inner_smul_right,real_inner_self_eq_norm_sq,hnorm]
    ring
  exact halfspace_surjective_covector_positive L hLsur hcone

#print axioms originalBallDefiner_hasFDerivAt
#print axioms originalBallParameter_normal_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
