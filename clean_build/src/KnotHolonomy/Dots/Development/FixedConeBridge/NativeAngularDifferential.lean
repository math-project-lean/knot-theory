import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularHardyBridge
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianFrame
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConePolar

/-! Exact angular derivative normalization on the genuine native meridian. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Unknotting.DiagramEquivalence
open SphereIntegration GaugeGeometry ReferenceConnection SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry (circlePoint)

/-- The positive actual circle tangent is its literal quarter-turn normal vector. -/
theorem circleCoordinates_mvfderiv_angular (z : Circle) :
    mvfderiv (𝓡 1) circleCoordinates z (DiagramReparametrization.angularDirection z) =
      NormalCone.quarterTurn (circleCoordinates z) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [← DiagramReparametrization.deriv_comp_angularCurve circleCoordinates_contMDiff]
  have heq : circleCoordinates ∘ DiagramReparametrization.angularCurve (Circle.exp t) =
      (fun x : ℝ => circleCoordinates (Circle.exp (t + x))) := by
    funext x
    simp only [comp_apply, DiagramReparametrization.angularCurve, Circle.exp_add]
  rw [heq]
  have hd := deriv_comp_const_add (fun x : ℝ => circleCoordinates (Circle.exp x)) t 0
  rw [hd, add_zero]
  change deriv (fun x : ℝ => circlePoint (Circle.exp x)) t =
    NormalCone.quarterTurn (circlePoint (Circle.exp t))
  rw [(circlePoint_exp_hasDerivAt t).deriv, NormalCone.quarterTurn_circle]

/-- The actual source derivative of a positive meridian before angular normalization. -/
theorem nativeMeridianSource_pushforward (K : Representative) (s : Circle)
    (r : TubeRadial K) (z : Circle) :
    nativeTubeSourceDerivativeEquiv K (nativeMeridianSource K s r z)
      (mfderiv (𝓡 1) sourceModel (nativeMeridianSource K s r) z
        (DiagramReparametrization.angularDirection z)) =
      (0, (r : ℝ) • NormalCone.quarterTurn (circleCoordinates z)) := by
  have hm := (nativeMeridianSource_contMDiff K s r).mdifferentiable (by simp) z
  have hi : MDifferentiableAt sourceModel sourceModel
      (fun x : nativeTubeSourceOpen K => (x : Source)) (nativeMeridianSource K s r z) :=
    (show ContMDiff sourceModel sourceModel ∞
      (fun x : nativeTubeSourceOpen K => (x : Source)) from contMDiff_subtype_val).mdifferentiable
        (by simp) _
  change mfderiv sourceModel sourceModel (fun x : nativeTubeSourceOpen K => (x : Source))
    (nativeMeridianSource K s r z)
      (mfderiv (𝓡 1) sourceModel (nativeMeridianSource K s r) z
        (DiagramReparametrization.angularDirection z)) = _
  rw [← mfderiv_comp_apply z hi hm]
  change mfderiv (𝓡 1) sourceModel
    (fun q : Circle => (s, (r : ℝ) • circleCoordinates q)) z
      (DiagramReparametrization.angularDirection z) = _
  have hr : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (fun _ : Circle => (r : ℝ)) z :=
    mdifferentiableAt_const
  have hc := circleCoordinates_contMDiff.mdifferentiable (by simp) z
  have hs : MDifferentiableAt (𝓡 1) (𝓡 1) (fun _ : Circle => s) z := mdifferentiableAt_const
  have hrc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2)
      (fun q : Circle => (r : ℝ) • circleCoordinates q) z := hr.smul hc
  erw [mfderiv_prodMk hs hrc]
  apply Prod.ext
  · change mfderiv (𝓡 1) (𝓡 1) (fun _ : Circle => s) z
      (DiagramReparametrization.angularDirection z) = 0
    rw [mfderiv_const]
    rfl
  · change mvfderiv (𝓡 1) (fun q : Circle => (r : ℝ) • circleCoordinates q) z
      (DiagramReparametrization.angularDirection z) = _
    rw [mvfderiv_fun_smul hr hc]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, mvfderiv_const, zero_apply,
      zero_smul, add_zero, circleCoordinates_mvfderiv_angular]

/-- The native unit cone-angular vector is literally nu/r times the meridian tangent. -/
theorem nativeMeridianSource_coneAngular (K : Representative) (nu : ℝ) (s : Circle)
    (r : TubeRadial K) (z : Circle) :
    nativeTubeSourceConeFrame K nu (nativeMeridianSource K s r z) 2 =
      (nu / (r : ℝ)) • mfderiv (𝓡 1) sourceModel (nativeMeridianSource K s r) z
        (DiagramReparametrization.angularDirection z) := by
  apply (nativeTubeSourceDerivativeEquiv K (nativeMeridianSource K s r z)).injective
  rw [map_smul, nativeMeridianSource_pushforward]
  change nativeTubeSourceDerivativeEquiv K _
    ((nativeTubeSourceDerivativeEquiv K _).symm _ ) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change (0 : TangentSpace (𝓡 1) s) = (nu / (r : ℝ)) • (0 : TangentSpace (𝓡 1) s)
    rw [smul_zero]
  · change NormalCone.coneAngularUnit nu ((r : ℝ) • circleCoordinates z) =
      (nu / (r : ℝ)) • ((r : ℝ) • NormalCone.quarterTurn (circleCoordinates z))
    simp only [NormalCone.coneAngularUnit, NormalCone.angularUnit, norm_smul,
      Real.norm_eq_abs, abs_of_pos r.property.1, circleCoordinates_norm, mul_one,
      map_smul, smul_smul, div_eq_mul_inv]
    module

/-- Exact native principal derivative of a genuine scalar coefficient. -/
theorem nativeMeridianPrincipalDerivative (K : Representative) (nu : ℝ)
    (f : nativeTubeSourceOpen K → ℂ) (hf : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ f)
    (s : Circle) (r : TubeRadial K) (z : Circle) :
    nativeTubePrincipalDerivative K nu f (nativeMeridianSource K s r z) 2 =
      (nu / (r : ℝ)) • smoothCircleAngularDerivative (f ∘ nativeMeridianSource K s r) z := by
  rw [nativeTubePrincipalDerivative, nativeMeridianSource_coneAngular, map_smul]
  congr 1
  rw [smoothCircleAngularDerivative, mvfderiv_comp z
    (hf.mdifferentiable (by simp) _) ((nativeMeridianSource_contMDiff K s r).mdifferentiable (by simp) z)]
  rfl

/-- The literal negative root angular derivative, in the actual normalized frame. -/
def nativeRootAngularDerivative (K : Representative) (nu omega : ℝ)
    (f : nativeTubeSourceOpen K → ℂ) (x : nativeTubeSourceOpen K) : ℂ :=
  nativeTubePrincipalDerivative K nu f x 2 -
    ((nu * omega / ‖x.1.2‖ : ℝ) : ℂ) * (2 * Complex.I * f x)

theorem nativeRootAngularDerivative_meridian (K : Representative) (nu omega : ℝ)
    (f : nativeTubeSourceOpen K → ℂ) (hf : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ f)
    (s : Circle) (r : TubeRadial K) (z : Circle) :
    nativeRootAngularDerivative K nu omega f (nativeMeridianSource K s r z) =
      (nu / (r : ℝ)) •
        (smoothCircleAngularDerivative (f ∘ nativeMeridianSource K s r) z -
          Complex.I * ((2 * omega : ℝ) : ℂ) * f (nativeMeridianSource K s r z)) := by
  rw [nativeRootAngularDerivative, nativeMeridianPrincipalDerivative K nu f hf,
    nativeMeridianSource_norm]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end KnotHolonomy.Dots.Development.FixedConeBridge
