import Pro002Resume.NativeMetricTransport
import Pro002Resume.SignChartMFDeriv

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartTangent (sign)
open Pro002Resume.SignChartReselection
open Pro002Resume.NativeMetricTransport

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AmbientOrientationSignTransport

/-- The four actual covariant orientation slots cancel the same central
sign. This is a numerical equality for the original alternating form. -/
theorem alternating_four_sign_invariant
    (A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → Model 4) (b : Bool) :
    A (fun i => sign b • v i) = A v := by
  rw [A.map_smul_univ]
  cases b <;> norm_num [Pro002Resume.SignChartTangent.sign]

theorem alternating_four_sign_product_invariant
    (A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → Model 4) (b c : Bool) :
    A (fun i => (sign b * sign c) • v i) = A v := by
  simp only [mul_smul]
  rw [alternating_four_sign_invariant, alternating_four_sign_invariant]

variable {M : Type*} [TopologicalSpace M]
  [cOld : ChartedSpace (Model 4) M] [hOld : IsManifold (𝓡 4) ∞ M]

theorem unchanged_orientation_coefficients_smooth (s : M → Bool)
    (o : SmoothOrientation (n := 4) M) (a : M) :
    let topForm := o.topForm
    letI := signChartedSpace (E := Model 4) s
    ContDiffOn ℝ ∞
      (fun x => topForm ((extChartAt (𝓡 4) a).symm x) (chartFrame a x))
      (extChartAt (𝓡 4) a).target := by
  intro topForm
  let c := extChartAt (𝓡 4) a
  let f := fun x => topForm (c.symm x) (chartFrame a x)
  let b := fun x : Model 4 => sign (s a) • x
  have hf : ContDiffOn ℝ ∞ f c.target := o.coefficients_smooth a
  have hb : ContDiff ℝ ∞ b := contDiff_const_smul (sign (s a))
  have hc : ContDiffOn ℝ ∞ (f ∘ b) (b ⁻¹' c.target) :=
    hf.comp hb.contDiffOn (fun _ hx => hx)
  have ht := signed_extChartAt_target (n := 4) s a
  have hinv := signed_extChartAt_symm (n := 4) s a
  have hframe := chartFrame_sign_transport_at (n := 4) s a
  letI := signChartedSpace (E := Model 4) s
  letI := @signChartedSpace_isManifold (Model 4) M _ _ _ cOld hOld s
  rw [ht]
  apply hc.congr
  intro x hx
  have hframes : chartFrame a x =
      fun i => (sign (s (c.symm (b x))) * sign (s a)) •
        @chartFrame 4 M _ cOld a (b x) i := by
    funext i
    exact hframe x hx i
  rw [hinv x, hframes]
  exact alternating_four_sign_product_invariant _ _ _ _

/-- The actual original numerical orientation form in dimension four,
with its smoothness proof transported to the ambient sign charts. -/
def signTransportAmbientOrientation (o : SmoothOrientation (n := 4) M) (s : M → Bool) :
    @SmoothOrientation 4 M _ (signChartedSpace (E := Model 4) s) :=
  @SmoothOrientation.mk 4 M _ (signChartedSpace (E := Model 4) s)
    o.topForm o.nonvanishing (unchanged_orientation_coefficients_smooth s o)

theorem signTransportAmbientOrientation_topForm
    (o : SmoothOrientation (n := 4) M) (s : M → Bool)
    (q : M) (v : Fin 4 → Model 4) :
    @SmoothOrientation.topForm 4 M _ (signChartedSpace (E := Model 4) s)
      (signTransportAmbientOrientation o s) q v = o.topForm q v := rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AmbientOrientationSignTransport
