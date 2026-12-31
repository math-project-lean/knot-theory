import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoefficientSmoothField
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeHessianScalarProduct
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear

/-! Genuine physical first-order coefficients of the original smooth native
Hessian. The zero-order matrix is obtained by applying that actual Hessian to
constant physical coefficient sections. The principal scalar Leibniz term is
the proved native Clifford action. No exterior graph admission is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SU2HilbertTrace
open SphereIntegration GaugeGeometry ManifoldConnections SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

private def nativeFiberCoordinatesLinear (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p : Complement K) : ExtendedFiber K p →ₗ[ℝ] RealForm where
  toFun := fiberCoordinates K nu z₀ p
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c u := by ext i; fin_cases i <;> rfl

private def nativeSmoothCoordinatesLinear (K : Representative) (nu : ℝ)
    (z₀ : Circle) : SmoothExtended K →ₗ[ℝ] (Complement K → RealForm) where
  toFun u := fieldCoordinates K nu z₀ (smoothNativeField K u)
  map_add' := smoothCoordinates_add K nu z₀
  map_smul' := smoothCoordinates_smul K nu z₀

private theorem nativeSmoothCoordinatesLinear_injective (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    Function.Injective (nativeSmoothCoordinatesLinear K nu z₀) := by
  intro u v h
  have hp : ∀ p, smoothNativeField K u p = smoothNativeField K v p := by
    intro p
    have he := congrArg (fiberReconstruct K nu z₀ p) (congrFun h p)
    change fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p (smoothNativeField K u p)) =
      fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p (smoothNativeField K v p)) at he
    simpa only [fiberReconstruct_coordinates K hnu] using he
  apply Prod.ext
  · ext p
    exact congrArg Prod.fst (hp p)
  · ext p w
    exact congrArg (fun q : ExtendedFiber K p => q.2 w) (hp p)

/-- The actual orthonormal physical coefficients of every original smooth field
are smooth in the unchanged complement manifold. -/
theorem nativeSmoothCoordinates_contMDiff (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : SmoothExtended K) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞
      (fieldCoordinates K nu z₀ (smoothNativeField K u)) := by
  have hzero : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun p => u.1 p) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff
  have hone (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞
      (fun p => u.2 p (patchedConeFrame K nu z₀ p i)) := by
    let s := coneSmoothOneFormEvaluate K (fun p => patchedConeFrame K nu z₀ p i)
      (patchedConeFrame_contMDiff K hnu z₀ i) u.2
    exact (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp s.contMDiff
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact hzero
  · exact hone 0
  · exact hone 1
  · exact hone 2

/-- Constant physical coefficients reconstructed in the original native
zero-form and one-form carriers, linearly in the physical coefficient. -/
def nativeConstantCoefficients (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : RealForm →ₗ[ℝ] SmoothExtended K where
  toFun v := scalarTestField K hnu z₀ (fun _ => (1 : ℝ)) contMDiff_const v
  map_add' u v := by
    apply nativeSmoothCoordinatesLinear_injective K hnu z₀
    change fieldCoordinates K nu z₀ (smoothNativeField K
      (scalarTestField K hnu z₀ (fun _ => (1 : ℝ)) contMDiff_const (u+v))) =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (scalarTestField K hnu z₀ (fun _ => (1 : ℝ)) contMDiff_const u +
         scalarTestField K hnu z₀ (fun _ => (1 : ℝ)) contMDiff_const v))
    rw [smoothCoordinates_add]
    funext p
    simp only [Pi.add_apply, scalarTestField_coordinates, one_smul]
  map_smul' c u := by
    apply nativeSmoothCoordinatesLinear_injective K hnu z₀
    change fieldCoordinates K nu z₀ (smoothNativeField K
      (scalarTestField K hnu z₀ (fun _ => (1 : ℝ)) contMDiff_const (c • u))) =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (c • scalarTestField K hnu z₀ (fun _ => (1 : ℝ)) contMDiff_const u))
    rw [smoothCoordinates_smul]
    funext p
    simp only [Pi.smul_apply, scalarTestField_coordinates, one_smul]

@[simp] theorem nativeConstantCoefficients_coordinates (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (v : RealForm) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeConstantCoefficients K hnu z₀ v)) =
      fun _ => v := by
  funext p
  exact (congrFun (scalarTestField_coordinates K hnu z₀
    (fun _ => (1 : ℝ)) contMDiff_const v) p).trans (one_smul ℝ v)

/-- The actual zero-order matrix of the original Hessian in the physical frame. -/
def nativeHessianZerothCoefficient (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p : Complement K) : RealForm →L[ℝ] RealForm :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.proj p).comp (nativeSmoothCoordinatesLinear K nu z₀)).comp
      ((nativeConeExtendedHessian K hnu z₀ A hA hreg).comp
        (nativeConstantCoefficients K hnu z₀)))

@[simp] theorem nativeHessianZerothCoefficient_apply (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p : Complement K) (v : RealForm) :
    nativeHessianZerothCoefficient K hnu z₀ A hA hreg p v =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu z₀ A hA hreg
          (nativeConstantCoefficients K hnu z₀ v))) p := rfl

/-- Smoothness of the entire actual finite-dimensional zero-order matrix. -/
theorem nativeHessianZerothCoefficient_contMDiff (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm →L[ℝ] RealForm) ∞
      (nativeHessianZerothCoefficient K hnu z₀ A hA hreg) := by
  let d := Module.finrank ℝ RealForm
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e1 := ContinuousLinearEquiv.ofFinrankEq hd
  let e2 := (e1.arrowCongr (1 : RealForm ≃L[ℝ] RealForm)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp (nativeHessianZerothCoefficient K hnu z₀ A hA hreg), ← e2.symm_comp_self]
  exact e2.symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.mpr fun i => nativeSmoothCoordinates_contMDiff K hnu z₀ _)

/-- Exact physical-coordinate native Leibniz identity for the original Hessian. -/
theorem nativeHessian_scalar_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg (smoothExtendedMultiply K f hf u))) p =
      f p • fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu z₀ A hA hreg u)) p +
      cliffordVector (patchedConeCovectorL2Coordinates K nu z₀ p (mvfderiv (𝓡 3) f p))
        (fieldCoordinates K nu z₀ (smoothNativeField K u) p) := by
  have h := congrArg (nativeFiberCoordinatesLinear K nu z₀ p)
    (nativeHessian_scalar_product K hnu z₀ A hA hreg f hf u p)
  rw [map_add, map_smul] at h
  change fiberCoordinates K nu z₀ p _ = f p • fiberCoordinates K nu z₀ p _ +
    fiberCoordinates K nu z₀ p _ at h
  rw [nativeClifford_coordinates K hnu] at h
  exact h

/-- On every true scalar times constant physical field, both the actual
principal term and the actual zero-order matrix are explicitly identified. -/
theorem nativeHessian_constant_scalar_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (v : RealForm) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg
        (smoothExtendedMultiply K f hf (nativeConstantCoefficients K hnu z₀ v)))) p =
      f p • nativeHessianZerothCoefficient K hnu z₀ A hA hreg p v +
      cliffordVector (patchedConeCovectorL2Coordinates K nu z₀ p (mvfderiv (𝓡 3) f p)) v := by
  simpa only [nativeHessianZerothCoefficient_apply, nativeConstantCoefficients_coordinates]
    using nativeHessian_scalar_coordinates K hnu z₀ A hA hreg f hf
      (nativeConstantCoefficients K hnu z₀ v) p

end KnotHolonomy.Dots.Development.FixedConeBridge
