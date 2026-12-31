import KnotHolonomy.Dots.Development.SmoothTorusDescent.Transport

/-! Actual tangent lifting through the fixed torus covering, derived from the
proved local smooth section. No global tangent trivialization is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.BoundaryTransport

/-- The derivative of the actual covering is surjective at each plane point,
because the proved local smooth section differentiates to a right inverse. -/
theorem planeToTorus_mfderiv_surjective (p : Plane) :
    Function.Surjective (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p) := by
  let q := planeToTorus p
  have he : planeToTorus ∘ torusLocalLift p = id :=
    funext (torusLocalLift_projects p)
  have hL : MDifferentiableAt torusModel 𝓘(ℝ, Plane) (torusLocalLift p) q :=
    (torusLocalLift_contMDiffAt p).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ, Plane) torusModel planeToTorus (torusLocalLift p q) :=
    (planeToTorus_contMDiff (torusLocalLift p q)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp q hP hL
  rw [he, mfderiv_id] at hd
  have hc : torusLocalLift p q = p := torusLocalLift_center p
  rw [hc] at hd
  intro u
  refine ⟨mfderiv torusModel 𝓘(ℝ, Plane) (torusLocalLift p) q u, ?_⟩
  exact (congrArg (fun L => L u) hd).symm

/-- Every actual torus tangent has a genuine lifted plane velocity. -/
theorem liftedTangent_surjective (p : Plane) : Function.Surjective (liftedTangent p) := by
  intro u
  obtain ⟨w, hw⟩ := planeToTorus_mfderiv_surjective p u
  refine ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) p w, ?_⟩
  simpa only [liftedTangent, ContinuousLinearEquiv.symm_apply_apply] using hw

end KnotHolonomy.Dots.Development.SmoothTorusDescent
