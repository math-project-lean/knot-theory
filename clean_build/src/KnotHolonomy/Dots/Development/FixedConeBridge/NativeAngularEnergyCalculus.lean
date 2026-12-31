import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularEnergyRows
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeFourCoefficientDerivative

/-!
# Genuine source differential calculus for the native polar Clifford expression

Regularity and the constant form-index maps are supplied for the actual native
four-coefficient derivative. No formal derivation operator is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual four source coefficients, including the genuine moving-frame
one-form contractions, are smooth as a physical Hilbert-valued function. -/
theorem nativeExtendedTubeCoefficients_contMDiff (K : Representative) (nu : ℝ) (u : SmoothExtended K) :
    ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ (nativeExtendedTubeCoefficients K nu u) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro j
  fin_cases j
  · exact ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff).comp
      (nativeTubeParam_contMDiff K)
  · exact nativeTubeOneFormCoefficient_contMDiff K nu u.2 0
  · exact nativeTubeOneFormCoefficient_contMDiff K nu u.2 1
  · exact nativeTubeOneFormCoefficient_contMDiff K nu u.2 2

/-- The original pulled-A native derivative applied to arbitrary actual four-function input. -/
def nativePolarFourDerivative (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K) (i : Fin 3) : RealForm :=
  nativeFourDerivative K (nativeTubeMatrixPullback K A) (nativeTubeMatrixPullback_su2 K A hA)
    f x (nativeTubeSourceConeFrame K nu x i)

theorem nativeExtendedTubeDerivative_eq_polar (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeExtendedTubeDerivative K nu A hA u x i =
      nativePolarFourDerivative K nu A hA (nativeExtendedTubeCoefficients K nu u) x i := rfl

private theorem nativeFourDerivative_contMDiff (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (hreg : ContMDiff sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel (nativeTubeSourceOpen K) => C z.proj z.2))
    (f : nativeTubeSourceOpen K → RealForm) (hf : ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ f)
    (W : (x : nativeTubeSourceOpen K) → TangentSpace sourceModel x)
    (hW : ContMDiff sourceModel sourceModel.tangent ∞
      (fun x => (W x : TangentBundle sourceModel (nativeTubeSourceOpen K)))) :
    ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ (fun x => nativeFourDerivative K C hC f x (W x)) := by
  have hpi : ContMDiff (M' := Fin 4 → HilbertSU2) sourceModel 𝓘(ℝ, Fin 4 → HilbertSU2) ∞
      (fun (x : nativeTubeSourceOpen K) (j : Fin 4) =>
        (hilbertNativeAdjointConnection sourceModel C hC (fun y => f y j) x (W x) : HilbertSU2)) := by
    apply (contMDiff_pi_space (Fi := fun _ : Fin 4 => HilbertSU2)).mpr
    intro j
    have hj : ContMDiff (M' := HilbertSU2) sourceModel 𝓘(ℝ, HilbertSU2) ∞ (fun y => f y j) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hf
    have he : ContMDiff (M' := HilbertSU2) sourceModel.tangent 𝓘(ℝ, HilbertSU2) ∞
        (fun z : TangentBundle sourceModel (nativeTubeSourceOpen K) =>
          hilbertNativeAdjointConnection sourceModel C hC (fun y => f y j) z.proj z.2) :=
      hilbertNativeAdjointConnection_evaluation_contMDiff sourceModel C hC hreg _ hj
    have h := he.comp hW
    exact h
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp hpi

/-- Smoothness of the actual native derivative output follows from the original
connection, the actual smooth input, and the actual source-frame regularity. -/
theorem nativePolarFourDerivative_contMDiff (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : nativeTubeSourceOpen K → RealForm) (hf : ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ f)
    (i : Fin 3) :
    ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ (fun x => nativePolarFourDerivative K nu A hA f x i) :=
  nativeFourDerivative_contMDiff K (nativeTubeMatrixPullback K A)
    (nativeTubeMatrixPullback_su2 K A hA) (nativeTubeMatrixPullback_contMDiff K A hreg)
    f hf (fun x => nativeTubeSourceConeFrame K nu x i) (nativeTubeSourceConeFrame_contMDiff K nu i)

theorem fourColorAction_nativeAngularRotation (L : HilbertSU2 →L[ℝ] HilbertSU2) (u : RealForm) :
    fourColorAction L (nativeAngularRotation u) = nativeAngularRotation (fourColorAction L u) := by
  ext j
  fin_cases j <;> simp [fourColorAction, nativeAngularRotationVector]

theorem fourColorAction_nativeCliffordAxis (L : HilbertSU2 →L[ℝ] HilbertSU2) (i : Fin 3) (u : RealForm) :
    fourColorAction L (nativeCliffordAxis i u) = nativeCliffordAxis i (fourColorAction L u) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [fourColorAction, nativeCliffordAxis, SpatialHessian.cliffordVector]

private theorem nativeFourDerivative_formMap (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (L : RealForm →L[ℝ] RealForm)
    (hL : ∀ (M : HilbertSU2 →L[ℝ] HilbertSU2) (u : RealForm),
      fourColorAction M (L u) = L (fourColorAction M u))
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) f x) (v : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC (fun y => L (f y)) x v = L (nativeFourDerivative K C hC f x v) := by
  have hl : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) (fun y => L (f y)) x :=
    L.differentiableAt.comp_mdifferentiableAt hf
  have hd := clm_mvfderiv_comp sourceModel L hf
  rw [nativeFourDerivative_apply K C hC _ x hl,
    nativeFourDerivative_apply K C hC f x hf, hd, hL, map_add]
  rfl

/-- The actual color derivative commutes with the constant covector rotation J. -/
theorem nativePolarFourDerivative_rotation (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) f x) (i : Fin 3) :
    nativePolarFourDerivative K nu A hA (fun y => nativeAngularRotation (f y)) x i =
      nativeAngularRotation (nativePolarFourDerivative K nu A hA f x i) :=
  nativeFourDerivative_formMap K _ _ nativeAngularRotation fourColorAction_nativeAngularRotation f x hf _

/-- The actual color derivative commutes with each actual constant signed Clifford map. -/
theorem nativePolarFourDerivative_clifford (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) f x) (i j : Fin 3) :
    nativePolarFourDerivative K nu A hA (fun y => nativeCliffordAxis j (f y)) x i =
      nativeCliffordAxis j (nativePolarFourDerivative K nu A hA f x i) :=
  nativeFourDerivative_formMap K _ _ (nativeCliffordAxis j)
    (fun M u => fourColorAction_nativeCliffordAxis M j u) f x hf _

/-- The native Leibniz formula retains the actual scalar manifold derivative. -/
theorem nativePolarFourDerivative_smul (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (a : nativeTubeSourceOpen K → ℝ) (f : nativeTubeSourceOpen K → RealForm)
    (x : nativeTubeSourceOpen K)
    (ha : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) a x)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) f x) (i : Fin 3) :
    nativePolarFourDerivative K nu A hA (fun y => a y • f y) x i =
      a x • nativePolarFourDerivative K nu A hA f x i +
        nativeTubePrincipalDerivative K nu a x i • f x := by
  have hm (L : HilbertSU2 →L[ℝ] HilbertSU2) (c : ℝ) (u : RealForm) :
      fourColorAction L (c • u) = c • fourColorAction L u := by
    ext j
    simp [fourColorAction]
  have haf : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) (fun y => a y • f y) x := ha.smul hf
  rw [nativePolarFourDerivative, nativeFourDerivative_apply K _ _ _ x haf,
    nativePolarFourDerivative, nativeFourDerivative_apply K _ _ f x hf,
    mvfderiv_fun_smul ha hf]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hm, smul_add,
    nativeTubePrincipalDerivative]
  abel

end KnotHolonomy.Dots.Development.FixedConeBridge
