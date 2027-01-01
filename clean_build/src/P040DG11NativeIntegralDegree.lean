import P040DG11IntegralSupportBridge
import P040DG11CoefficientContribution
import P040DG11LocalDegreeEvaluation

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005

/-- Transfer the proved integral local degree to the exact native quotient
used by finite localization. The canonical comparison is natural for both
actual maps, so no coefficient or class is changed. -/
theorem native_integral_ball_degree
    (r : ℝ) (hr : 0 < r) (L : E4 ≃L[ℝ] E4)
    (F : C(ball (0:E4) r,E4))
    (hF : MapsTo F ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ))
    (avoid : ∀ w : ball (0:E4) r, w ≠ ⟨0,mem_ball_self hr⟩ →
      ∀ s : I, L w + (s:ℝ) • (F w - L w) ≠ 0) :
    Coefficient.supportMap integralSingularCoefficients 4
      {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)} F hF =
    (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
      Coefficient.supportMap integralSingularCoefficients 4
        {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)}
        (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) := by
  ext a
  apply (literalRelativeHIso 4 ({(0:E4)}ᶜ)).toLinearEquiv.injective
  have f := literalRelativeHIso_natural 4 _ _ F hF a
  have j := literalRelativeHIso_natural 4 _ _
    (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) a
  have action := LinearMap.congr_fun (ball_map_sign_of_homotopy r hr L F hF avoid)
    ((literalRelativeHIso 4 _).hom.hom a)
  cases hs : SignType.sign (LinearMap.det L.toLinearMap) <;>
    simp only [hs] at action ⊢ <;>
    simp at action ⊢ <;>
    first
    | exact f.trans action
    | exact f.trans (action.trans (congrArg (fun x => -x) j.symm))
    | exact f.trans (action.trans j.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
