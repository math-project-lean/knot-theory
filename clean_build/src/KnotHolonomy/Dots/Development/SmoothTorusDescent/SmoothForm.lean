import KnotHolonomy.Dots.Development.SmoothTorusDescent.AngularForm

/-!
# Smoothness on the actual tangent bundle

These are smoothness statements on the existing torus tangent bundle, not
pointwise smoothness in a silently fixed copy of its model fiber. Ambient
coordinate derivatives are obtained from the proved smooth tangent map.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus

/-- The actual ambient velocity of a smooth complex-valued torus function is
smooth on the existing tangent bundle. -/
theorem coordinateVelocity_contMDiff (f : TorusSource → ℂ)
    (hf : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff torusModel.tangent 𝓘(ℝ, ℂ) ∞
      (fun u : TangentBundle torusModel TorusSource => mvfderiv torusModel f u.proj u.2) := by
  have ht := hf.contMDiff_tangentMap (m := ∞) (by simp)
  have hs := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp ht
  exact hs

/-- The angular ambient pairing is smooth as a function of the actual tangent vector. -/
theorem angularVelocity_contMDiff (f : TorusSource → ℂ)
    (hf : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff torusModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle torusModel TorusSource =>
        (star (f u.proj) * mvfderiv torusModel f u.proj u.2).im) := by
  have hb : ContMDiff torusModel.tangent torusModel ∞
      (fun u : TangentBundle torusModel TorusSource => u.proj) := contMDiff_proj _
  have hc := Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (hf.comp hb)
  have hv := coordinateVelocity_contMDiff f hf
  have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun a : ℂ × ℂ => a.1 * a.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  exact Complex.imCLM.contMDiff.comp (hmul.comp (hc.prodMk_space hv))

/-- The angular one-form is globally smooth on the genuine tangent bundle. -/
theorem torusAngularForm_contMDiff :
    ContMDiff torusModel.tangent 𝓘(ℝ, Plane) ∞
      (fun u : TangentBundle torusModel TorusSource => torusAngularForm u.proj u.2) := by
  have hm := angularVelocity_contMDiff meridianCoordinate meridianCoordinate_contMDiff
  have hl := angularVelocity_contMDiff longitudeCoordinate longitudeCoordinate_contMDiff
  simpa only [torusAngularForm, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    circleAngularRate_apply, Circle.coe_inv_eq_conj, meridianCoordinate, longitudeCoordinate,
    Complex.star_def] using hm.prodMk_space hl

/-- The actual su(2)-valued torus connection is a globally smooth tangent-dependent one-form. -/
theorem torusConnection_contMDiff (omega v : ℝ) :
    ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle torusModel TorusSource => torusConnection omega v u.proj u.2) :=
  (constantConnection omega v).contMDiff.comp torusAngularForm_contMDiff

end KnotHolonomy.Dots.Development.SmoothTorusDescent
