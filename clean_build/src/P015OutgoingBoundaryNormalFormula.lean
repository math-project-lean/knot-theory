import P015OutgoingBoundaryNormal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)
open GC01

theorem originalBallParameter_normal_formula
    (f : EuclideanHalfSpace 4 → E4) (z : EuclideanHalfSpace 4)
    (hzero : z.val.ofLp 0 = 0) (hnorm : ‖f z‖ = 1)
    (hball : ∀ a, ‖f a‖ ≤ 1)
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z)
    (v : E4) :
    (-2 : ℝ)*inner ℝ (f z) (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z v) =
      v.ofLp 0 * ((-2 : ℝ)*inner ℝ (f z)
        (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z normalUnit4)) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let D := mfderiv I (𝓡 4) f z
  let L : E4 →L[ℝ] ℝ := ((-2 : ℝ) • innerSL ℝ (f z)).comp D
  have hd := (originalBallDefiner_hasFDerivAt (f z)).hasMFDerivAt.comp z hf.hasMFDerivAt
  have hcone : ∀ w : E4, 0 ≤ w.ofLp 0 → 0 ≤ L w := by
    intro w hw
    have hg := hd.2
    change HasFDerivWithinAt (fun a : E4 => ballDefiner (f (I.symm a))) L (range I) (I z) at hg
    have hr : range I = {a : E4 | 0 ≤ a.ofLp 0} := by
      ext a
      exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩
    rw [hr] at hg
    apply halfspace_differential_nonneg (fun a => ballDefiner (f (I.symm a))) L (I z)
      hzero ?_ ?_ hg w hw
    · rw [I.left_inv]
      simp [ballDefiner,hnorm]
    · intro a
      rw [ballDefiner,real_inner_self_eq_norm_sq]
      have h := hball (I.symm a)
      have hn := norm_nonneg (f (I.symm a))
      nlinarith
  exact halfspace_covector_normal_formula L hcone v

#print axioms originalBallParameter_normal_formula
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
