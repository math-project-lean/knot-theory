import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularDifferential

/-!
# Angular Hardy bound in the original native patched-cone measure

The source coefficient is an actual smooth function on the punctured native
tube. Its circle graph and its nu/r derivative are supplied by the preceding
modules. The integrals below use the original patchedConeMeasure. The result
controls inverse radius by the angular reference derivative. It does not
claim that the full native Hessian graph norm controls that derivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace NNReal ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
open SphereIntegration GaugeGeometry ReferenceConnection SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.TwistedCircleGap KnotHolonomy.Analysis.TwistedCircleDomain
open KnotHolonomy.Analysis.SU2BoundaryAngular

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Taking the genuine root coordinate commutes with the actual native principal derivative. -/
theorem nativeTubePrincipalDerivative_root (K : Representative) (nu : ℝ)
    (f : nativeTubeSourceOpen K → HilbertSU2)
    (hf : ContMDiff sourceModel 𝓘(ℝ, HilbertSU2) ∞ f) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubePrincipalDerivative K nu (fun y => (f y).snd) x i =
      (nativeTubePrincipalDerivative K nu f x i).snd := by
  change mvfderiv sourceModel ((WithLp.sndL 2 ℝ ℝ ℂ) ∘ f) x
    (nativeTubeSourceConeFrame K nu x i) = _
  rw [mvfderiv_comp x (WithLp.sndL 2 ℝ ℝ ℂ).differentiableAt.mdifferentiableAt
    (hf.mdifferentiable (by simp) x), mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- The scalar derivative in the Hardy bound is the genuine root coordinate
of the existing original-reference connection, including its factor two. -/
theorem nativeRootAngularDerivative_eq_reference (K : Representative) (nu omega : ℝ)
    (f : nativeTubeSourceOpen K → HilbertSU2)
    (hf : ContMDiff sourceModel 𝓘(ℝ, HilbertSU2) ∞ f) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeRootAngularDerivative K nu omega (fun y => (f y).snd) x =
      (nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) f x 2).snd := by
  rw [nativeRootAngularDerivative, nativeTubePrincipalDerivative_root K nu f hf,
    nativeTubeReferenceDerivative_angular K omega nu f x hx,
    hilbertAdjoint_generator_coordinates]
  simp [root, Complex.real_smul]

theorem nativeRootAngularDerivative_continuous (K : Representative) (nu omega : ℝ)
    (f : nativeTubeSourceOpen K → ℂ) (hf : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ f) :
    Continuous (nativeRootAngularDerivative K nu omega f) := by
  have hp : Continuous (fun x : nativeTubeSourceOpen K => nativeTubePrincipalDerivative K nu f x 2) :=
    ((mvfderiv_evaluation_contMDiff sourceModel f hf).comp
      (nativeTubeSourceConeFrame_contMDiff K nu 2)).continuous
  have hr : Continuous (fun x : nativeTubeSourceOpen K => ‖x.1.2‖) :=
    (continuous_snd.comp continuous_subtype_val).norm
  have hc : Continuous (fun x : nativeTubeSourceOpen K => nu * omega / ‖x.1.2‖) :=
    continuous_const.div hr (fun x => norm_ne_zero_iff.mpr x.property.2)
  exact hp.sub ((Complex.continuous_ofReal.comp hc).mul
    ((continuous_const.mul continuous_const).mul hf.continuous))

/-- Literal zero extension from the native tube, used only to formulate restricted native integrals. -/
def nativeTubeExtension (K : Representative) (f : nativeTubeSourceOpen K → ℂ)
    (p : Complement K) : ℂ := by
  classical
  exact if hp : p ∈ puncturedTube K then f (nativeTubeSourceOfPoint K p hp) else 0

theorem nativeTubeExtension_measurable (K : Representative)
    (f : nativeTubeSourceOpen K → ℂ) (hf : Continuous f) :
    Measurable (nativeTubeExtension K f) := by
  classical
  have hi : Continuous (fun p : puncturedTube K => nativeTubeSourceOfPoint K p p.property) :=
    (tubeInverse_contMDiffOn K).continuousOn.domRestrict.subtype_mk _
  exact Measurable.dite (hf.comp hi).measurable measurable_const
    (puncturedTube_isOpen K).measurableSet

theorem nativeTubeExtension_tubePolarPoint (K : Representative)
    (f : nativeTubeSourceOpen K → ℂ) (s : TubeAngle) (r : TubeRadial K) (z : TubeAngle) :
    nativeTubeExtension K f (tubePolarPoint K s r z) =
      f (nativeMeridianSource K (AddCircle.homeomorphCircle' s) r (AddCircle.homeomorphCircle' z)) := by
  rw [nativeTubeExtension, dite_eq_left (tubePolarPoint_mem_tube K s r z)]
  congr 1
  apply Subtype.ext
  exact tubeInverse_tubePolarPoint K s r z

/-- Exact normalized-Haar L2 energy of a continuous circle coefficient. -/
theorem circleL2_lintegral_enorm_sq (f : C(TubeAngle, ℂ)) :
    (∫⁻ z : TubeAngle, ‖f z‖ₑ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖toCircleL2 (2 * Real.pi) f‖ₑ ^ 2 := by
  rw [Lp.enorm_def]
  unfold toCircleL2
  rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := (2 : ENNReal))
    (𝕜 := ℂ) AddCircle.haarAddCircle f)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (μ := AddCircle.haarAddCircle (T := 2 * Real.pi))
    (by norm_num) f.continuous.aestronglyMeasurable
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using h.symm

theorem toCircleL2_real_smul_norm (c : ℝ) (f : C(TubeAngle, ℂ)) :
    ‖toCircleL2 (2 * Real.pi) (c • f)‖ = |c| * ‖toCircleL2 (2 * Real.pi) f‖ := by
  change ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℝ (c • f)‖ =
    |c| * ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℝ f‖
  rw [map_smul, norm_smul, Real.norm_eq_abs]

/-- Squared Hardy estimate on each genuine native meridian, with the actual nu/r factor. -/
theorem nativeMeridian_angular_hardy (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (ha : 0 < a) (hb : b < 1 / 2) (homega : omega ∈ Icc a b)
    (f : nativeTubeSourceOpen K → ℂ) (hf : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ f)
    (s : Circle) (r : TubeRadial K) :
    ENNReal.ofReal (nu * boundaryGap a b) ^ 2 *
      (∫⁻ z : TubeAngle,
        ‖(r : ℝ)⁻¹ • f (nativeMeridianSource K s r (AddCircle.homeomorphCircle' z))‖ₑ ^ 2
          ∂AddCircle.haarAddCircle) ≤
      ∫⁻ z : TubeAngle,
        ‖nativeRootAngularDerivative K nu omega f
          (nativeMeridianSource K s r (AddCircle.homeomorphCircle' z))‖ₑ ^ 2
            ∂AddCircle.haarAddCircle := by
  let F := f ∘ nativeMeridianSource K s r
  have hF := hf.comp (nativeMeridianSource_contMDiff K s r)
  let v := smoothCircleValue F hF
  let d := negativeScalarDerivative (2 * Real.pi) (2 * omega) v (smoothCircleDerivative F hF)
  have hg : boundaryGap a b * ‖toCircleL2 (2 * Real.pi) v‖ ≤
      ‖toCircleL2 (2 * Real.pi) d‖ := smoothCircle_native_gap ha hb homega F hF
  have hn : (nu * boundaryGap a b) *
      ‖toCircleL2 (2 * Real.pi) ((r : ℝ)⁻¹ • v)‖ ≤
      ‖toCircleL2 (2 * Real.pi) ((nu / (r : ℝ)) • d)‖ := by
    rw [toCircleL2_real_smul_norm, toCircleL2_real_smul_norm,
      abs_of_pos (inv_pos.mpr r.property.1), abs_of_pos (div_pos hnu r.property.1)]
    calc
      _ = (nu / (r : ℝ)) * (boundaryGap a b * ‖toCircleL2 (2 * Real.pi) v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (div_nonneg hnu.le r.property.1.le)
  have he : ENNReal.ofReal (nu * boundaryGap a b) *
      ‖toCircleL2 (2 * Real.pi) ((r : ℝ)⁻¹ • v)‖ₑ ≤
      ‖toCircleL2 (2 * Real.pi) ((nu / (r : ℝ)) • d)‖ₑ := by
    simpa only [ENNReal.ofReal_mul (mul_nonneg hnu.le (boundaryGap_pos ha hb).le), ofReal_norm]
      using ENNReal.ofReal_le_ofReal hn
  have hs := pow_le_pow_left' he 2
  rw [mul_pow, ← circleL2_lintegral_enorm_sq, ← circleL2_lintegral_enorm_sq] at hs
  convert hs using 1
  · congr 1
  · apply lintegral_congr
    intro z
    rw [nativeRootAngularDerivative_meridian K nu omega f hf]
    rfl

/-- Inverse native radius applied to a genuine source coefficient. -/
def nativeInverseRadius (K : Representative) (f : nativeTubeSourceOpen K → ℂ)
    (x : nativeTubeSourceOpen K) : ℂ := ‖x.1.2‖⁻¹ • f x

theorem nativeInverseRadius_continuous (K : Representative)
    (f : nativeTubeSourceOpen K → ℂ) (hf : Continuous f) :
    Continuous (nativeInverseRadius K f) :=
  ((continuous_snd.comp continuous_subtype_val).norm.inv₀
    (fun x => norm_ne_zero_iff.mpr x.property.2)).smul hf

/-- The genuine native Hardy inequality in the original patched-cone measure.
The true longitudinal speed, polar radius, and both normalized Haar factors
are supplied by the proved native measure formula and cancel identically. -/
theorem nativeTube_angular_hardy (K : Representative) {nu a b omega R : ℝ}
    (hnu : 0 < nu) (ha : 0 < a) (hb : b < 1 / 2) (homega : omega ∈ Icc a b)
    (hR : R ≤ innerRadius K) (f : nativeTubeSourceOpen K → ℂ)
    (hf : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ f) :
    ENNReal.ofReal (nu * boundaryGap a b) ^ 2 *
      (∫⁻ p in complementTubeBall K R,
        ‖nativeTubeExtension K (nativeInverseRadius K f) p‖ₑ ^ 2 ∂patchedConeMeasure K nu) ≤
      ∫⁻ p in complementTubeBall K R,
        ‖nativeTubeExtension K (nativeRootAngularDerivative K nu omega f) p‖ₑ ^ 2
          ∂patchedConeMeasure K nu := by
  let c := ENNReal.ofReal (nu * boundaryGap a b) ^ 2
  have hc : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hv := (nativeTubeExtension_measurable K (nativeInverseRadius K f)
    (nativeInverseRadius_continuous K f hf.continuous)).enorm.pow_const 2
  have hd := (nativeTubeExtension_measurable K (nativeRootAngularDerivative K nu omega f)
    (nativeRootAngularDerivative_continuous K nu omega f hf)).enorm.pow_const 2
  rw [patchedConeMeasure_lintegral_inner_haarPolar K hnu hR _ hv,
    patchedConeMeasure_lintegral_inner_haarPolar K hnu hR _ hd]
  change c * (_ * _) ≤ _ * _
  rw [← mul_assoc, mul_comm c, mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' c _ hc]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' c _ hc]
  apply lintegral_mono
  intro r
  dsimp only
  rw [← mul_assoc, mul_comm c, mul_assoc]
  apply mul_le_mul_right
  have hh := nativeMeridian_angular_hardy K hnu ha hb homega f hf
    (AddCircle.homeomorphCircle' s) r
  simpa only [nativeTubeExtension_tubePolarPoint, nativeInverseRadius,
    nativeMeridianSource_norm] using hh

/-- Concrete consumer for each of the four original smooth native root coefficients. -/
theorem nativeExtended_angular_hardy (K : Representative) {nu a b omega R : ℝ}
    (hnu : 0 < nu) (ha : 0 < a) (hb : b < 1 / 2) (homega : omega ∈ Icc a b)
    (hR : R ≤ innerRadius K) (u : SmoothExtended K) (j : Fin 4) :
    ENNReal.ofReal (nu * boundaryGap a b) ^ 2 *
      (∫⁻ p in complementTubeBall K R,
        ‖nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j)) p‖ₑ ^ 2
          ∂patchedConeMeasure K nu) ≤
      ∫⁻ p in complementTubeBall K R,
        ‖nativeTubeExtension K
          (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j)) p‖ₑ ^ 2
            ∂patchedConeMeasure K nu :=
  nativeTube_angular_hardy K hnu ha hb homega hR _ (nativeExtendedRootCoefficient_contMDiff K nu u j)

end KnotHolonomy.Dots.Development.FixedConeBridge
