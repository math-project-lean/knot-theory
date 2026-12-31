import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularHardy
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePointwiseManifoldCurvature
import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalCurvature

/-!
# Actual reference covariant commutators in the native moving tube frame

The full manifold Lie-bracket correction is retained. The actual reference's
inner flatness supplies zero curvature; it is not introduced as a new analytic
assumption. The input section is genuinely globally smooth in this module.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Transport the already proved genuine manifold curvature identity through
the fixed Hilbert/actual-su2 equivalence, with actual first-derivative regularity. -/
theorem hilbertNative_mlieBracket_of_flat (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → HilbertSU2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ)
    (p : Complement K) (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))) p)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K))) p)
    (hflat : complementCurvature K A p (X p) (Y p) = 0) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
        (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) -
      hilbertNativeAdjointConnection (𝓡 3) A hA
        (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA σ q (X q)) p (Y p) =
      hilbertNativeAdjointConnection (𝓡 3) A hA σ p (VectorField.mlieBracket (𝓡 3) X Y p) := by
  let τ := fun q => toActual (σ q)
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ τ := toActual.contDiff.comp_contMDiff hσ
  have he := hilbertNativeAdjointConnection_evaluation_contMDiff (𝓡 3) A hA hreg σ hσ
  have hDX : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2)
      (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA σ q (X q)) p :=
    ((he.contMDiffAt.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp p hX).mdifferentiableAt (by norm_num)
  have hDY : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2)
      (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p :=
    ((he.contMDiffAt.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp p hY).mdifferentiableAt (by norm_num)
  have hx : (fun q => toActual (hilbertNativeAdjointConnection (𝓡 3) A hA σ q (X q))) =
      (fun q => nativeAdjointConnection (𝓡 3) A hA τ q (X q)) := by
    funext q
    exact hilbertNativeAdjointConnection_toActual (𝓡 3) A hA σ q (X q)
      (hσ.mdifferentiable (by simp) q)
  have hy : (fun q => toActual (hilbertNativeAdjointConnection (𝓡 3) A hA σ q (Y q))) =
      (fun q => nativeAdjointConnection (𝓡 3) A hA τ q (Y q)) := by
    funext q
    exact hilbertNativeAdjointConnection_toActual (𝓡 3) A hA σ q (Y q)
      (hσ.mdifferentiable (by simp) q)
  have hc := nativeAdjointConnection_mlieBracket_curvature_of_at K A hA hreg τ hτ p X Y hX hY
  rw [hflat, zero_mul, mul_zero, sub_self] at hc
  apply toActual.injective
  rw [map_sub, hilbertNativeAdjointConnection_toActual (𝓡 3) A hA _ p (X p) hDY,
    hilbertNativeAdjointConnection_toActual (𝓡 3) A hA _ p (Y p) hDX,
    hilbertNativeAdjointConnection_toActual (𝓡 3) A hA σ p _ (hσ.mdifferentiable (by simp) p), hx, hy]
  apply Subtype.ext
  exact sub_eq_zero.mp hc

/-- The original reference covariant derivative in a genuine native tube direction. -/
def nativeReferenceFrameDerivative (K : Representative) (nu omega : ℝ)
    (σ : Complement K → HilbertSU2) (p : Complement K) (j : Fin 3) : HilbertSU2 :=
  hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) σ p (nativeTubeConeVectorField K nu j p)

/-- Actual reference flatness and the true longitude/radial frame bracket supply commutation. -/
theorem nativeReferenceFrameDerivative_longitude_radial (K : Representative) (nu omega : ℝ)
    (σ : Complement K → HilbertSU2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ)
    {p : Complement K} (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega σ q 1) p 0 =
      nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega σ q 0) p 1 := by
  have hf : complementCurvature K (referenceConnection K omega) p = 0 :=
    referenceCurvature_zero_near K omega hp hr
  have hc := hilbertNative_mlieBracket_of_flat K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ p
    (nativeTubeConeVectorField K nu 0) (nativeTubeConeVectorField K nu 1)
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 0).of_le (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 1).of_le (by simp)) (by rw [hf]; rfl)
  rw [nativeTubeConeVectorField_longitude_radial K nu hp, map_zero] at hc
  exact sub_eq_zero.mp hc

/-- Actual reference flatness and the true longitude/angular bracket supply commutation. -/
theorem nativeReferenceFrameDerivative_longitude_angular (K : Representative) (nu omega : ℝ)
    (σ : Complement K → HilbertSU2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ)
    {p : Complement K} (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega σ q 2) p 0 =
      nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega σ q 0) p 2 := by
  have hf : complementCurvature K (referenceConnection K omega) p = 0 :=
    referenceCurvature_zero_near K omega hp hr
  have hc := hilbertNative_mlieBracket_of_flat K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ p
    (nativeTubeConeVectorField K nu 0) (nativeTubeConeVectorField K nu 2)
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 0).of_le (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 2).of_le (by simp)) (by rw [hf]; rfl)
  rw [nativeTubeConeVectorField_longitude_angular K nu hp, map_zero] at hc
  exact sub_eq_zero.mp hc

/-- The radial/angular commutator contains the actual negative inverse-radius
term. It is supplied by the original reference curvature and genuine Lie bracket. -/
theorem nativeReferenceFrameDerivative_radial_angular (K : Representative) (nu omega : ℝ)
    (σ : Complement K → HilbertSU2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ)
    {p : Complement K} (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega σ q 2) p 1 -
      nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega σ q 1) p 2 =
      -‖(tubeInverse K p).2‖⁻¹ • nativeReferenceFrameDerivative K nu omega σ p 2 := by
  have hf : complementCurvature K (referenceConnection K omega) p = 0 :=
    referenceCurvature_zero_near K omega hp hr
  have hc := hilbertNative_mlieBracket_of_flat K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ p
    (nativeTubeConeVectorField K nu 1) (nativeTubeConeVectorField K nu 2)
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 1).of_le (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 2).of_le (by simp)) (by rw [hf]; rfl)
  rw [nativeTubeConeVectorField_radial_angular K nu hp, map_smul] at hc
  exact hc

end KnotHolonomy.Dots.Development.FixedConeBridge
