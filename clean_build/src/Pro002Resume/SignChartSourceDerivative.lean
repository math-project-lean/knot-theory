import Pro002Resume.SignChartMFDeriv

noncomputable section
open Set Function
open Pro002Resume.SignChartTangent (sign sign_mul_self)
open Pro002Resume.SignChartReselection
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Pro002Resume.SignChartSourceDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hOld : IsManifold 𝓘(ℝ,E) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace N] [ChartedSpace H N]

/-- Pointwise differentiability is independent of this re-selection of source charts. -/
theorem mdifferentiableAt_from_signedCharts_iff (s : M → Bool) (f : M → N) (q : M) :
    let oldP := MDifferentiableAt 𝓘(ℝ,E) J f q
    letI := signChartedSpace (E := E) s
    MDifferentiableAt 𝓘(ℝ,E) J f q ↔ oldP := by
  let Φ := Pro002Resume.ChartReselection.identityDiffeomorph
    (selectedChart (E := E) s) (fun q => by simp)
    (selectedChart_mem_maximalAtlas (E := E) s)
  let cNew := signChartedSpace (E := E) s
  have hForward := @Diffeomorph.mdifferentiable ℝ _ E _ _ E _ _ E _ E _
    𝓘(ℝ,E) 𝓘(ℝ,E) M _ cOld M _ cNew ∞ Φ (by simp)
  have hBackward := @ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ 𝓘(ℝ,E)
    M _ cNew E _ _ E _ 𝓘(ℝ,E) M _ cOld id q ∞
    (@Diffeomorph.contMDiff_invFun ℝ _ E _ _ E _ _ E _ E _
      𝓘(ℝ,E) 𝓘(ℝ,E) M _ cOld M _ cNew ∞ Φ) (by simp)
  constructor
  · intro h
    exact @MDifferentiableAt.comp ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ cOld
      E _ _ E _ 𝓘(ℝ,E) M _ cNew F _ _ H _ J N _ _ id q f h (hForward q)
  · intro h
    exact @MDifferentiableAt.comp ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ cNew
      E _ _ E _ 𝓘(ℝ,E) M _ cOld F _ _ H _ J N _ _ id q f h hBackward

/-- The actual manifold derivative changes by the source-point sign.
The proof uses the derivative of the identity diffeomorphism, not a chosen replacement frame. -/
theorem mfderiv_from_signedCharts (s : M → Bool) (f : M → N) (q : M)
    (hf : MDifferentiableAt 𝓘(ℝ,E) J f q) :
    let oldD := mfderiv 𝓘(ℝ,E) J f q
    letI := signChartedSpace (E := E) s
    mfderiv 𝓘(ℝ,E) J f q = sign (s q) • oldD := by
  let Φ := Pro002Resume.ChartReselection.identityDiffeomorph
    (selectedChart (E := E) s) (fun q => by simp)
    (selectedChart_mem_maximalAtlas (E := E) s)
  have hfNew := (mdifferentiableAt_from_signedCharts_iff J s f q).mpr hf
  let dOld : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) J f q
  let cNew := signChartedSpace (E := E) s
  have hForward := @Diffeomorph.mdifferentiable ℝ _ E _ _ E _ _ E _ E _
    𝓘(ℝ,E) 𝓘(ℝ,E) M _ cOld M _ cNew ∞ Φ (by simp)
  have hId := @Pro002Resume.SignChartMFDeriv.identity_mfderiv_into_signedCharts
    E M _ _ _ cOld hOld s q
  have hc := @mfderiv_comp ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ cOld
    E _ _ E _ 𝓘(ℝ,E) M _ cNew F _ _ H _ J N _ _ id q f hfNew (hForward q)
  rw [hId] at hc
  let dNew : E →L[ℝ] F := @mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ cNew
    F _ _ H _ J N _ _ f q
  change dOld = dNew.comp (sign (s q) • ContinuousLinearMap.id ℝ E) at hc
  change dNew = sign (s q) • dOld
  ext v
  have hv := congrArg (fun L : E →L[ℝ] F => L v) hc
  change dOld v = dNew (sign (s q) • v) at hv
  rw [map_smul] at hv
  change dNew v = sign (s q) • dOld v
  rw [hv, smul_smul, sign_mul_self, one_smul]

end Pro002Resume.SignChartSourceDerivative
