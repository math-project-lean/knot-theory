import KnotHolonomy.Geometry.SeifertRadialPushIn
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304BallAmbientIsotopyExtension

open KnotHolonomy.Geometry.SeifertRadialPushIn

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def cutoffTime (r : ℝ) : unitInterval :=
  ⟨Real.smoothTransition (4 * r - 1),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

private theorem cutoffTime_zero {r : ℝ} (hr : r ≤ (1 / 4 : ℝ)) :
    cutoffTime r = 0 := by
  apply Subtype.ext
  change Real.smoothTransition (4 * r - 1) = 0
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cutoffTime_one {r : ℝ} (hr : (1 / 2 : ℝ) ≤ r) :
    cutoffTime r = 1 := by
  apply Subtype.ext
  change Real.smoothTransition (4 * r - 1) = 1
  exact Real.smoothTransition.one_of_one_le (by linarith)

private theorem cutoffTime_contMDiff :
    ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ cutoffTime := by
  have hlin : ContDiff ℝ ∞ (fun r : ℝ => 4 * r - 1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hb : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (4 * r - 1)) :=
    Real.smoothTransition.contDiff.comp hlin
  apply (contMDiff_iff_comp_subtypeVal_Icc
    (x := (0 : ℝ)) (y := 1) (f := cutoffTime)).2
  exact ⟨hb.continuous.subtype_mk _, hb.contMDiff⟩

private def radialAction (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4) : E4 :=
  ‖x‖ • (Phi (cutoffTime ‖x‖, unitDirection x) : E4)

private theorem radialAction_zero (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    radialAction Phi 0 = 0 := by
  simp only [radialAction, norm_zero, zero_smul]

private theorem radialAction_norm (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4) :
    ‖radialAction Phi x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp only [radialAction_zero, norm_zero]
  · exact norm_smul_sphere ‖x‖ (norm_pos_iff.mpr hx)
      (Phi (cutoffTime ‖x‖, unitDirection x))

private theorem radialAction_of_norm_le_quarter
    (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4)
    (hx : ‖x‖ ≤ (1 / 4 : ℝ)) : radialAction Phi x = x := by
  by_cases hx0 : x = 0
  · subst x
    exact radialAction_zero Phi
  · unfold radialAction
    rw [cutoffTime_zero hx, Phi.apply_zero]
    exact norm_smul_unitDirection hx0

private theorem radialAction_symm_apply
    (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4) :
    radialAction Phi.symm (radialAction Phi x) = x := by
  by_cases hx : x = 0
  · subst x
    rw [radialAction_zero, radialAction_zero]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hd : unitDirection (radialAction Phi x) =
        Phi (cutoffTime ‖x‖, unitDirection x) :=
      unitDirection_smul_sphere ‖x‖ hr (Phi (cutoffTime ‖x‖, unitDirection x))
    have hc : Phi.symm (cutoffTime ‖x‖,
        Phi (cutoffTime ‖x‖, unitDirection x)) = unitDirection x :=
      Phi.symm_apply_apply (cutoffTime ‖x‖, unitDirection x)
    change ‖radialAction Phi x‖ •
      (Phi.symm (cutoffTime ‖radialAction Phi x‖,
        unitDirection (radialAction Phi x)) : E4) = x
    rw [radialAction_norm Phi x, hd, hc]
    exact norm_smul_unitDirection hx

private theorem radialAction_apply_symm
    (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4) :
    radialAction Phi (radialAction Phi.symm x) = x := by
  simpa only [TauCeti.Diffeotopy.symm_symm] using radialAction_symm_apply Phi.symm x

private theorem radialAction_contMDiff
    (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (radialAction Phi) := by
  intro x
  by_cases hx : x = 0
  · subst x
    have hEq : radialAction Phi =ᶠ[𝓝 (0 : E4)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : E4)
        (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      apply radialAction_of_norm_le_quarter Phi y
      have hy' : ‖y‖ < (1 / 4 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hy
      exact hy'.le
    exact contMDiffAt_id.congr_of_eventuallyEq hEq
  · have hn : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : E4 => ‖y‖) x :=
      (contDiffAt_norm ℝ hx).contMDiffAt
    have ht : ContMDiffAt 𝓘(ℝ, E4) (𝓡∂ 1) ∞
        (fun y : E4 => cutoffTime ‖y‖) x :=
      (cutoffTime_contMDiff ‖x‖).comp x hn
    have hd : ContMDiffAt 𝓘(ℝ, E4) (𝓡 3) ∞ unitDirection x :=
      unitDirection_contMDiffAt hx
    have hp : ContMDiffAt 𝓘(ℝ, E4) ((𝓡∂ 1).prod (𝓡 3)) ∞
        (fun y : E4 => (cutoffTime ‖y‖, unitDirection y)) x := ht.prodMk hd
    have hPhi : ContMDiffAt 𝓘(ℝ, E4) (𝓡 3) ∞
        (fun y : E4 => Phi (cutoffTime ‖y‖, unitDirection y)) x :=
      ContMDiffAt.comp
        (I := 𝓘(ℝ, E4))
        (I' := (𝓡∂ 1).prod (𝓡 3))
        (I'' := 𝓡 3)
        (n := ∞)
        (f := fun y : E4 => (cutoffTime ‖y‖, unitDirection y))
        (g := fun p : unitInterval × S3 => Phi p)
        x
        ((TauCeti.Diffeotopy.contMDiff Phi)
          (cutoffTime ‖x‖, unitDirection x))
        hp
    have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (fun z : S3 => (z : E4)) :=
      contMDiff_coe_sphere
    have hv : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞
        (fun y : E4 => (Phi (cutoffTime ‖y‖, unitDirection y) : E4)) x :=
      (hcoe (Phi (cutoffTime ‖x‖, unitDirection x))).comp x hPhi
    exact hn.smul hv

private theorem radialAction_sphere (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (z : S3) :
    radialAction Phi (z : E4) = (Phi.final z : E4) := by
  have hz : ‖(z : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hd : unitDirection (z : E4) = z := by
    simpa only [one_smul] using unitDirection_smul_sphere (1 : ℝ) zero_lt_one z
  unfold radialAction
  rw [hz, cutoffTime_one (by norm_num : (1 / 2 : ℝ) ≤ 1), hd, one_smul, Phi.final_apply]

/-- A norm-preserving flat ambient extension of an identity-start sphere diffeotopy. -/
def ballAmbientExtension (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) : E4 ≃ₘ[ℝ] E4 where
  toEquiv :=
    { toFun := radialAction Phi
      invFun := radialAction Phi.symm
      left_inv := radialAction_symm_apply Phi
      right_inv := radialAction_apply_symm Phi }
  contMDiff_toFun := radialAction_contMDiff Phi
  contMDiff_invFun := radialAction_contMDiff Phi.symm

theorem norm_apply (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4) :
    ‖ballAmbientExtension Phi x‖ = ‖x‖ :=
  radialAction_norm Phi x

theorem apply_sphere (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (z : S3) :
    ballAmbientExtension Phi (z : E4) = (Phi.final z : E4) :=
  radialAction_sphere Phi z

theorem apply_of_norm_le_quarter
    (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (x : E4) (hx : ‖x‖ ≤ (1 / 4 : ℝ)) :
    ballAmbientExtension Phi x = x :=
  radialAction_of_norm_le_quarter Phi x hx

end KnotHolonomy.ProofExecution20261021.Task0304BallAmbientIsotopyExtension
