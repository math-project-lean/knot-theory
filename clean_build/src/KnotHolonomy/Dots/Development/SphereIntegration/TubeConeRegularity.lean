import KnotHolonomy.Dots.Development.SphereIntegration.TubeProductConeMetric

/-! Genuine smoothness of the product-cone quadratic form on the actual
punctured source tangent bundle, using the literal manifold tangent maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalFrame
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Smooth actual longitudinal speed squared; no speed-one normalization. -/
theorem tubeSpeedSquared_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => tubeLongitudinalSpeed K s ^ 2) := by
  have h := (contDiff_inner (𝕜 := ℝ) (E := E4)).comp_contMDiff
    ((angularTangent_contMDiff K).prodMk_space (angularTangent_contMDiff K))
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, tubeLongitudinalSpeed] using h

/-- Actual longitude coefficient on the source tangent bundle is smooth. -/
theorem tubeLongitudeVelocity_contMDiff :
    ContMDiff sourceModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle sourceModel Source => tubeLongitudeForm u.proj.1 u.2.1) := by
  have hf : ContMDiff sourceModel (𝓡 1) ∞ (Prod.fst : Source → Circle) := contMDiff_fst
  have h := tubeLongitudeForm_contMDiff.comp (hf.contMDiff_tangentMap (by simp))
  convert h using 1
  funext u
  simp only [Function.comp_def, tangentMap, mfderiv_fst]
  rfl

/-- Actual normal velocity uses the target tangent conversion explicitly. -/
theorem tubeNormalVelocity_contMDiff :
    ContMDiff sourceModel.tangent 𝓘(ℝ, E2) ∞
      (fun u : TangentBundle sourceModel Source => tubeSourceNormalVelocity u.proj u.2) := by
  have hf : ContMDiff sourceModel 𝓘(ℝ, E2) ∞ (Prod.snd : Source → E2) := contMDiff_snd
  have h := (contMDiff_snd_tangentBundle_modelSpace E2 𝓘(ℝ, E2) (n := ∞)).comp
    (hf.contMDiff_tangentMap (by simp))
  convert h using 1
  funext u
  simp only [Function.comp_def, tangentMap, mfderiv_snd]
  rfl

/-- Smoothness on the genuine tangent bundle off the normal axis. The shared
model tangent topology is retained throughout. -/
theorem tubeProductConeTensor_quadratic_contMDiffOn (K : Representative) (nu : ℝ) :
    ContMDiffOn sourceModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle sourceModel Source => tubeProductConeTensor K nu u.proj u.2 u.2)
      {u | u.proj.2 ≠ 0} := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun u : TangentBundle sourceModel Source => u.proj) := contMDiff_proj _
  have hs := (tubeSpeedSquared_contMDiff K).comp (contMDiff_fst.comp hb)
  have hz : ContMDiff sourceModel.tangent 𝓘(ℝ, E2) ∞
      (fun u : TangentBundle sourceModel Source => u.proj.2) := contMDiff_snd.comp hb
  intro u hu
  have ht := (NormalCone.metricTensor_contDiffAt nu hu).contMDiffAt.comp u (hz u)
  have hn := (ht.clm_apply (tubeNormalVelocity_contMDiff u)).clm_apply (tubeNormalVelocity_contMDiff u)
  have hl := ((hs u).mul (tubeLongitudeVelocity_contMDiff u)).mul (tubeLongitudeVelocity_contMDiff u)
  convert (hl.add hn).contMDiffWithinAt using 1
  funext v
  rw [tubeProductConeTensor_apply]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
