import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrame
import KnotHolonomy.Dots.Development.SmoothTorusDescent.AngularForm

/-! A genuine smooth angular covector on the actual longitudinal circle.
It extracts scalar coefficients from the actual angular tangent, with no
identification of chart coordinates or model tangent norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SmoothTorusDescent

local instance : Fact (finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The literal ambient angular-rate covector on the actual source circle. -/
def tubeLongitudeForm (s : Circle) : TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  (circleAngularRate s).comp (mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) s)

theorem tubeLongitudeForm_angularDirection (s : Circle) :
    tubeLongitudeForm s (DiagramReparametrization.angularDirection s) = 1 := by
  have h := DiagramReparametrization.deriv_comp_angularCurve
    (contMDiff_coe_sphere (E := ℂ) (n := 1)) s
  have hv : mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) s
      (DiagramReparametrization.angularDirection s) = (s : ℂ) * Complex.I :=
    h.symm.trans (DiagramReparametrization.angularCurve_coe_hasDerivAt s).deriv
  simp only [tubeLongitudeForm, ContinuousLinearMap.comp_apply, hv, circleAngularRate_apply]
  rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  exact Complex.I_im

/-- Every actual longitudinal tangent is recovered by its true angular rate. -/
theorem tubeLongitudeForm_expansion (s : Circle) (u : TangentSpace (𝓡 1) s) :
    tubeLongitudeForm s u • DiagramReparametrization.angularDirection s = u := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
    (by change finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1; simp)
    (DiagramReparametrization.angularDirection_ne_zero s) u
  rw [← ha, map_smul, tubeLongitudeForm_angularDirection, smul_eq_mul, mul_one]

theorem tubeLongitudeForm_eq_zero_iff (s : Circle) (u : TangentSpace (𝓡 1) s) :
    tubeLongitudeForm s u = 0 ↔ u = 0 := by
  constructor
  · intro h
    simpa only [h, zero_smul] using (tubeLongitudeForm_expansion s u).symm
  · rintro rfl
    exact map_zero _

/-- Smoothness of the actual ambient circle velocity on its tangent bundle. -/
theorem circleAmbientVelocity_contMDiff :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℂ) ∞
      (fun u : TangentBundle (𝓡 1) Circle =>
        mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) u.proj u.2) :=
  (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp
    ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).contMDiff_tangentMap (by simp))

/-- Genuine global smoothness of angular coefficient extraction. -/
theorem tubeLongitudeForm_contMDiff :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 1) Circle => tubeLongitudeForm u.proj u.2) := by
  have hb : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
      (fun u : TangentBundle (𝓡 1) Circle => u.proj) := contMDiff_proj _
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hc : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℂ) ∞
      (fun u : TangentBundle (𝓡 1) Circle => (u.proj : ℂ)) :=
    hcoe.comp hb
  have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  intro u
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (u.proj : ℂ) :=
    contDiffAt_id.inv (Circle.coe_ne_zero u.proj)
  have hp := hmul.contMDiffAt.comp u
    ((hi.contMDiffAt.comp u (hc u)).prodMk_space (circleAmbientVelocity_contMDiff u))
  simpa only [tubeLongitudeForm, ContinuousLinearMap.comp_apply, circleAngularRate_apply,
    Circle.coe_inv, Function.comp_def, Complex.imCLM_apply] using Complex.imCLM.contMDiff.contMDiffAt.comp u hp

end KnotHolonomy.Dots.Development.SphereIntegration
