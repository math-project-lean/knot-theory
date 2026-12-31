import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeFrameMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Genuine smooth source-frame geometry retaining the nonconstant longitudinal speed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalFrame
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Actual speed is smooth because the actual knot derivative never vanishes. -/
theorem tubeLongitudinalSpeed_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (tubeLongitudinalSpeed K) := by
  intro s
  exact (contDiffAt_norm ℝ (angularTangent_ne_zero K s)).contMDiffAt.comp s (angularTangent_contMDiff K s)

/-- Genuine tangent-bundle smoothness of the circle angular direction. -/
theorem tubeAngularDirection_contMDiff :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun s : Circle => (⟨s, DiagramReparametrization.angularDirection s⟩ : TangentBundle (𝓡 1) Circle)) := by
  let F : Circle × ℝ → Circle := fun q => q.1 * Circle.exp q.2
  have hF : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ F :=
    contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd)
  let G : Circle → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
    fun s => ⟨(s, 0), (0, 1)⟩
  have hG : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞ G := by
    have hz : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
        (fun s : Circle => (⟨s, 0⟩ : TangentBundle (𝓡 1) Circle)) := contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ))
      (M := Circle) (M' := ℝ)).comp
      (hz.prodMk (contMDiff_const (c := (⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  have h := (hF.contMDiff_tangentMap (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp hG
  convert h using 1
  funext s
  have hd : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) F (s, 0) (0, 1) =
      DiagramReparametrization.angularDirection s := by
    rw [mfderiv_prod_eq_add_apply ((hF (s, 0)).mdifferentiableAt (by simp)), map_zero, zero_add]
    rfl
  simp only [comp_def, tangentMap, G, hd]
  apply TotalSpace.ext
  · simp [F]
  · rfl

/-- All three literal source-frame fields are smooth away from the true normal axis. -/
theorem tubeConeSourceFrame_contMDiffAt (K : Representative) (nu : ℝ) {x : Source}
    (hx : x.2 ≠ 0) (i : Fin 3) :
    ContMDiffAt sourceModel sourceModel.tangent ∞
      (fun q : Source => (⟨q, tubeConeSourceFrame K nu q i⟩ : TangentBundle sourceModel Source)) x := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => (tubeLongitudinalSpeed K s)⁻¹) :=
    (tubeLongitudinalSpeed_contMDiff K).inv₀ (fun s => (tubeLongitudinalSpeed_pos K s).ne')
  have hl := hs.smul_section tubeAngularDirection_contMDiff
  have hzC : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun s : Circle => (⟨s, 0⟩ : TangentBundle (𝓡 1) Circle)) :=
    contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))
  have hzN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun z : E2 => (⟨z, 0⟩ : TangentBundle 𝓘(ℝ, E2) E2)) :=
    contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E2))
  have hr : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun z : E2 => (⟨z, NormalCone.radialUnit z⟩ : TangentBundle 𝓘(ℝ, E2) E2)) x.2 :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (NormalCone.radialUnit_contDiffAt hx)
  have ha : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun z : E2 => (⟨z, NormalCone.coneAngularUnit nu z⟩ : TangentBundle 𝓘(ℝ, E2) E2)) x.2 :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr ((NormalCone.angularUnit_contDiffAt hx).const_smul nu)
  have hp := (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (I' := 𝓘(ℝ, E2))
    (M := Circle) (M' := E2) (n := ∞))
  fin_cases i
  · exact hp.contMDiffAt.comp x (((hl.comp contMDiff_fst) x).prodMk ((hzN.comp contMDiff_snd) x))
  · exact hp.contMDiffAt.comp x (((hzC.comp contMDiff_fst) x).prodMk (hr.comp x contMDiffAt_snd))
  · exact hp.contMDiffAt.comp x (((hzC.comp contMDiff_fst) x).prodMk (ha.comp x contMDiffAt_snd))

end KnotHolonomy.Dots.Development.SphereIntegration
