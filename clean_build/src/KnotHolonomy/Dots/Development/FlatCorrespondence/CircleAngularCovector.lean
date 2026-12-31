import KnotHolonomy.Dots.Development.SmoothTorusDescent.AngularForm

/-! The genuine scalar angular covector on the original circle, using the
existing ambient angular-rate map and the actual sphere inclusion derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Manifold Bundle
open KnotHolonomy.Dots.Development.SmoothTorusDescent
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- A true dependent circle covector, not an identification of its tangent
space with an arbitrary angular coordinate. -/
def circleNativeAngularForm (s : Circle) : TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  (circleAngularRate s).comp (mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) s)

/-- The actual tangent evaluation of the circle angular covector is smooth. -/
theorem circleNativeAngularForm_contMDiff :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => circleNativeAngularForm z.proj z.2) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun s : Circle => (s : ℂ)) := contMDiff_coe_sphere
  have hp : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
      (fun z : TangentBundle (𝓡 1) Circle => z.proj) := contMDiff_proj _
  have hb := hc.comp hp
  have hv : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℂ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => mvfderiv (𝓡 1) (fun s : Circle => (s : ℂ)) z.proj z.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp
      (hc.contMDiff_tangentMap (by simp))
  have hm : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ × ℂ => z.1 * z.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  have hmul := hm.comp ((Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hb).prodMk_space hv)
  simpa only [circleNativeAngularForm, ContinuousLinearMap.comp_apply,
    circleAngularRate_apply, Circle.coe_inv_eq_conj, Function.comp_def,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.imCLM_apply] using
      Complex.imCLM.contMDiff.comp hmul

/-- The old ambient angular-rate calculation for an arbitrary genuine real
linear phase, including the actual three-dimensional collar coordinates. -/
theorem circleAngularRate_linear_exp_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (p v : E) :
    circleAngularRate (Circle.exp (ℓ p))
      (fderiv ℝ (fun q : E => (Circle.exp (ℓ q) : ℂ)) p v) = ℓ v := by
  let phase : E →L[ℝ] ℂ := ℓ.smulRight Complex.I
  have hd : HasFDerivAt (fun q : E => (Circle.exp (ℓ q) : ℂ))
      ((Circle.exp (ℓ p) : ℂ) • phase) p := by
    simpa only [phase, Circle.coe_exp, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
      using phase.hasFDerivAt.cexp
  rw [hd.fderiv]
  simp only [circleAngularRate_apply, smul_apply, smul_eq_mul,
    phase, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  simp

/-- Pullback through the actual native circle exponential recovers precisely
the supplied linear phase on genuine tangent vectors. -/
theorem circleNativeAngularForm_linear_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (p : E) (v : TangentSpace 𝓘(ℝ, E) p) :
    circleNativeAngularForm (Circle.exp (ℓ p))
      (mfderiv 𝓘(ℝ, E) (𝓡 1) (fun q => Circle.exp (ℓ q)) p v) =
      ℓ (NormedSpace.fromTangentSpace p v) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun s : Circle => (s : ℂ)) := contMDiff_coe_sphere
  have he : ContMDiff 𝓘(ℝ, E) (𝓡 1) ∞ (fun q => Circle.exp (ℓ q)) :=
    contMDiff_circleExp.comp ℓ.contMDiff
  have hd := mvfderiv_comp_apply p ((hc _).mdifferentiableAt (by simp))
    ((he p).mdifferentiableAt (by simp)) v
  change circleAngularRate (Circle.exp (ℓ p))
    (mvfderiv (𝓡 1) (fun s : Circle => (s : ℂ)) (Circle.exp (ℓ p))
      (mfderiv 𝓘(ℝ, E) (𝓡 1) (fun q => Circle.exp (ℓ q)) p v)) = _
  rw [← hd, mvfderiv_eq_fderiv]
  exact circleAngularRate_linear_exp_fderiv ℓ p (NormedSpace.fromTangentSpace p v)

end KnotHolonomy.Dots.Development.FlatCorrespondence
