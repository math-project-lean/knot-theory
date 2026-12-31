import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularCurvature
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularEnergyRows
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarCoefficientExtension

/-!
# Actual tube coefficient germs in the native curvature commutator

The original moving-frame contractions need smoothness only on the actual
tube. Their global cutoff extensions supply the previously required smooth
section, and genuine native derivative locality transports both derivatives.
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

/-- Equality of actual section germs gives equality of the actual native connection.
The formula proves locality directly, with no regularity certificate in the input. -/
theorem hilbertNative_connection_congr_germ (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : Complement K → HilbertSU2} {p : Complement K} (hfg : f =ᶠ[𝓝 p] g)
    (v : TangentSpace (𝓡 3) p) :
    hilbertNativeAdjointConnection (𝓡 3) A hA f p v =
      hilbertNativeAdjointConnection (𝓡 3) A hA g p v := by
  have hd := hfg.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, HilbertSU2))
  simp only [hilbertNativeAdjointConnection_apply, mvfderiv, hd, hfg.eq_of_nhds]
  rfl

/-- Differentiating an actual germ along any actual direction field preserves the germ. -/
theorem hilbertNative_connection_germ (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : Complement K → HilbertSU2} {p : Complement K} (hfg : f =ᶠ[𝓝 p] g)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q) :
    (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA f q (X q)) =ᶠ[𝓝 p]
      (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA g q (X q)) :=
  hfg.eventuallyEq_nhds.mono (fun q hq => hilbertNative_connection_congr_germ K A hA hq (X q))

/-- The native flat-curvature commutator now applies to a genuinely tube-smooth
coefficient. Global smoothness is supplied by the proved actual cutoff extension. -/
theorem hilbertNative_mlieBracket_tube_of_flat (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → HilbertSU2)
    (hσ : ContMDiffOn (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ (puncturedTube K))
    {p : Complement K} (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K)
    (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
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
  have hg := nativeCollarCoefficientExtension_germ K σ hp hr
  have hXg := hilbertNative_connection_germ K A hA hg X
  have hYg := hilbertNative_connection_germ K A hA hg Y
  have hc := hilbertNative_mlieBracket_of_flat K A hA hreg (nativeCollarCoefficientExtension K σ)
    (nativeCollarCoefficientExtension_contMDiff K σ hσ) p X Y hX hY hflat
  rw [hilbertNative_connection_congr_germ K A hA hYg (X p),
    hilbertNative_connection_congr_germ K A hA hXg (Y p),
    hilbertNative_connection_congr_germ K A hA hg (VectorField.mlieBracket (𝓡 3) X Y p)] at hc
  exact hc

/-- The original coefficient germs satisfy all three actual reference-frame
commutators. Inner curvature and true frame brackets are supplied internally. -/
theorem nativeReferenceFrameDerivative_commutators_on_tube (K : Representative) (nu omega : ℝ)
    (σ : Complement K → HilbertSU2)
    (hσ : ContMDiffOn (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ (puncturedTube K))
    {p : Complement K} (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeReferenceFrameDerivative K nu omega (fun q => nativeReferenceFrameDerivative K nu omega σ q 1) p 0 =
        nativeReferenceFrameDerivative K nu omega (fun q => nativeReferenceFrameDerivative K nu omega σ q 0) p 1 ∧
      nativeReferenceFrameDerivative K nu omega (fun q => nativeReferenceFrameDerivative K nu omega σ q 2) p 0 =
        nativeReferenceFrameDerivative K nu omega (fun q => nativeReferenceFrameDerivative K nu omega σ q 0) p 2 ∧
      nativeReferenceFrameDerivative K nu omega (fun q => nativeReferenceFrameDerivative K nu omega σ q 2) p 1 -
        nativeReferenceFrameDerivative K nu omega (fun q => nativeReferenceFrameDerivative K nu omega σ q 1) p 2 =
        -‖(tubeInverse K p).2‖⁻¹ • nativeReferenceFrameDerivative K nu omega σ p 2 := by
  have hf : complementCurvature K (referenceConnection K omega) p = 0 :=
    referenceCurvature_zero_near K omega hp hr
  have hc (i j : Fin 3) := hilbertNative_mlieBracket_tube_of_flat K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) σ hσ hp hr
    (nativeTubeConeVectorField K nu i) (nativeTubeConeVectorField K nu j)
    ((nativeTubeConeVectorField_contMDiffAt K nu hp i).of_le (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp j).of_le (by simp)) (by rw [hf]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · have h := hc 0 1
    rw [nativeTubeConeVectorField_longitude_radial K nu hp, map_zero] at h
    exact sub_eq_zero.mp h
  · have h := hc 0 2
    rw [nativeTubeConeVectorField_longitude_angular K nu hp, map_zero] at h
    exact sub_eq_zero.mp h
  · have h := hc 1 2
    rw [nativeTubeConeVectorField_radial_angular K nu hp, map_smul] at h
    exact h

/-- The actual four native coefficient functions on the original complement. -/
def nativeExtendedComplementCoefficient (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (j : Fin 4) (p : Complement K) : HilbertSU2 :=
  ![u.1 p, u.2 p (nativeTubeConeVectorField K nu 0 p),
    u.2 p (nativeTubeConeVectorField K nu 1 p), u.2 p (nativeTubeConeVectorField K nu 2 p)] j

theorem nativeExtendedComplementCoefficient_contMDiffOn (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (nativeExtendedComplementCoefficient K nu u j)
      (puncturedTube K) := by
  intro p hp
  fin_cases j
  · exact (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff) p).contMDiffWithinAt
  · exact (nativeTubeOneFormContraction_contMDiffAt K nu u.2 hp 0).contMDiffWithinAt
  · exact (nativeTubeOneFormContraction_contMDiffAt K nu u.2 hp 1).contMDiffWithinAt
  · exact (nativeTubeOneFormContraction_contMDiffAt K nu u.2 hp 2).contMDiffWithinAt

theorem nativeExtendedComplementCoefficient_param (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) (x : nativeTubeSourceOpen K) :
    nativeExtendedComplementCoefficient K nu u j (nativeTubeParam K x) =
      nativeExtendedTubeCoefficients K nu u x j := by
  fin_cases j <;> simp [nativeExtendedComplementCoefficient, nativeExtendedTubeCoefficients,
    nativeTubeOneFormCoefficient, nativeTubeConeVectorField_param, nativeTubeOneFormPullback_frame]

/-- A concrete native smooth extended field supplies each coefficient and its
local smoothness to the actual radial/angular curvature commutator. -/
theorem nativeExtendedReference_radial_angular (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (j : Fin 4) {p : Complement K}
    (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega (nativeExtendedComplementCoefficient K nu u j) q 2) p 1 -
      nativeReferenceFrameDerivative K nu omega
        (fun q => nativeReferenceFrameDerivative K nu omega (nativeExtendedComplementCoefficient K nu u j) q 1) p 2 =
      -‖(tubeInverse K p).2‖⁻¹ •
        nativeReferenceFrameDerivative K nu omega (nativeExtendedComplementCoefficient K nu u j) p 2 :=
  (nativeReferenceFrameDerivative_commutators_on_tube K nu omega _
    (nativeExtendedComplementCoefficient_contMDiffOn K nu u j) hp hr).2.2

end KnotHolonomy.Dots.Development.FixedConeBridge
