import DG11R1005LocalDerivative
import DG11R1017Jacobian

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function DifferentialGeometry.Topology
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005

variable {V : Type} [AddCommGroup V]

/-- Naturality of the fixed local evaluator with the checked, literal
punctured-ball homotopy. Its value is the determinant sign times the value
on the actual ball-inclusion generator. -/
theorem punctured_ball_evaluation_of_homotopy
    (r : ℝ) (hr : 0 < r) (L : E4 ≃L[ℝ] E4)
    (F : C(ball (0:E4) r,E4))
    (hF : MapsTo F ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ))
    (avoid : ∀ w : ball (0:E4) r, w ≠ ⟨0,mem_ball_self hr⟩ →
      ∀ s : I, L w + (s:ℝ) • (F w - L w) ≠ 0)
    (evaluate : integralRelativeHomology 4 ({(0:E4)}ᶜ) →ₗ[ℤ] V)
    (c : integralRelativeHomology 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ)) :
    evaluate (integralRelativeHomologyMap 4 F hF c) =
      (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
        evaluate (integralRelativeHomologyMap 4
          (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) c) := by
  rw [ball_map_sign_of_homotopy r hr L F hF avoid]
  cases hs : SignType.sign (LinearMap.det L.toLinearMap) <;> simp [hs]

/-- A genuine differentiable regular zero supplies its own small punctured
ball and the exact local evaluation law; no local degree is assumed. -/
theorem regular_zero_local_evaluation
    (H : E4 → E4) (U : Set E4) (hu : IsOpen U) (h0 : (0:E4) ∈ U)
    (hc : ContinuousOn H U) (L : E4 ≃L[ℝ] E4) (hz : H 0 = 0)
    (hd : HasFDerivAt H (L:E4 →L[ℝ] E4) 0)
    (evaluate : integralRelativeHomology 4 ({(0:E4)}ᶜ) →ₗ[ℤ] V) :
    ∃ r : ℝ, ∃ hr : 0 < r, ball (0:E4) r ⊆ U ∧
      ∃ F : C(ball (0:E4) r,E4), (∀ w,F w = H w) ∧
      ∃ hF : MapsTo F ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ),
      ∀ c : integralRelativeHomology 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ),
        evaluate (integralRelativeHomologyMap 4 F hF c) =
          (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
            evaluate (integralRelativeHomologyMap 4
              (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) c) := by
  obtain ⟨r,hr,inside,F,hFval,hF,action⟩ :=
    local_derivative_relative_sign H U hu h0 hc L hz hd
  refine ⟨r,hr,inside,F,hFval,hF,?_⟩
  intro c
  rw [action]
  cases hs : SignType.sign (LinearMap.det L.toLinearMap) <;> simp [hs]

/-- The positive case preserves exactly the existing normal normalization. -/
theorem positive_ball_evaluation_of_homotopy
    (r : ℝ) (hr : 0 < r) (L : E4 ≃L[ℝ] E4)
    (positive : 0 < LinearMap.det L.toLinearMap)
    (F : C(ball (0:E4) r,E4))
    (hF : MapsTo F ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ))
    (avoid : ∀ w : ball (0:E4) r, w ≠ ⟨0,mem_ball_self hr⟩ →
      ∀ s : I, L w + (s:ℝ) • (F w - L w) ≠ 0)
    (evaluate : integralRelativeHomology 4 ({(0:E4)}ᶜ) →ₗ[ℤ] V)
    (c : integralRelativeHomology 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ)) :
    evaluate (integralRelativeHomologyMap 4 F hF c) =
      evaluate (integralRelativeHomologyMap 4
        (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) c) := by
  have e := punctured_ball_evaluation_of_homotopy r hr L F hF avoid evaluate c
  simpa only [sign_pos positive,SignType.coe_one,one_smul] using e

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
