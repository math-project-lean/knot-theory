import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularCurvatureLocal
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularEnergyCalculus

/-!
# Actual source commutators for the four native coefficients

Both derivatives are transported through the literal native tube parameter.
The global smooth section used by the curvature theorem is supplied by the
proved collar extension of the actual moving-frame coefficient. No commutator
or coefficient regularity estimate is assumed of the native input.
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

/-- Locality of the actual source coefficient derivative. -/
theorem nativeTubeCoefficientDerivative_congr_germ (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : nativeTubeSourceOpen K → HilbertSU2} {x : nativeTubeSourceOpen K}
    (hfg : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    nativeTubeCoefficientDerivative K nu A hA f x i =
      nativeTubeCoefficientDerivative K nu A hA g x i := by
  have hd := hfg.mfderiv_eq (I := sourceModel) (I' := 𝓘(ℝ, HilbertSU2))
  simp only [nativeTubeCoefficientDerivative, hilbertNativeAdjointConnection_apply,
    mvfderiv, hd, hfg.eq_of_nhds]
  rfl

/-- Source derivative germs follow directly from actual manifold locality. -/
theorem nativeTubeCoefficientDerivative_germ (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : nativeTubeSourceOpen K → HilbertSU2} {x : nativeTubeSourceOpen K}
    (hfg : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    (fun y => nativeTubeCoefficientDerivative K nu A hA f y i) =ᶠ[𝓝 x]
      (fun y => nativeTubeCoefficientDerivative K nu A hA g y i) :=
  hfg.eventuallyEq_nhds.mono (fun _ hy => nativeTubeCoefficientDerivative_congr_germ K nu A hA hy i)

/-- Repeated derivatives retain the actual germ equality. -/
theorem nativeTubeCoefficientDerivative_twice_congr_germ (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : nativeTubeSourceOpen K → HilbertSU2} {x : nativeTubeSourceOpen K}
    (hfg : f =ᶠ[𝓝 x] g) (i j : Fin 3) :
    nativeTubeCoefficientDerivative K nu A hA
        (fun y => nativeTubeCoefficientDerivative K nu A hA f y j) x i =
      nativeTubeCoefficientDerivative K nu A hA
        (fun y => nativeTubeCoefficientDerivative K nu A hA g y j) x i :=
  nativeTubeCoefficientDerivative_congr_germ K nu A hA
    (nativeTubeCoefficientDerivative_germ K nu A hA hfg j) i

set_option maxHeartbeats 800000 in
/-- Both native derivatives are genuinely pulled through the actual tube map.
The differentiated moving frame is smooth at each tube point by the original API. -/
theorem nativeTubeCoefficientDerivative_twice_pullback (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → HilbertSU2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ)
    (x : nativeTubeSourceOpen K) (i j : Fin 3) :
    nativeTubeCoefficientDerivative K nu A hA
        (fun y => nativeTubeCoefficientDerivative K nu A hA (σ ∘ nativeTubeParam K) y j) x i =
      hilbertNativeAdjointConnection (𝓡 3) A hA
        (fun q => hilbertNativeAdjointConnection (𝓡 3) A hA σ q (nativeTubeConeVectorField K nu j q))
        (nativeTubeParam K x) (nativeTubeConeVectorField K nu i (nativeTubeParam K x)) := by
  let G := fun q => hilbertNativeAdjointConnection (𝓡 3) A hA σ q (nativeTubeConeVectorField K nu j q)
  have he : (fun y => nativeTubeCoefficientDerivative K nu A hA (σ ∘ nativeTubeParam K) y j) =
      G ∘ nativeTubeParam K := by
    funext y
    change nativeTubeCoefficientDerivative K nu A hA (σ ∘ nativeTubeParam K) y j =
      hilbertNativeAdjointConnection (𝓡 3) A hA σ (nativeTubeParam K y)
        (nativeTubeConeVectorField K nu j (nativeTubeParam K y))
    rw [nativeTubeConeVectorField_param]
    exact
      nativeTubeHilbertConnection_pullback_frame K nu A hA σ y
        (hσ.mdifferentiable (by simp) _) j
  have hev := hilbertNativeAdjointConnection_evaluation_contMDiff (𝓡 3) A hA hreg σ hσ
  have hv := nativeTubeConeVectorField_contMDiffAt K nu
    (nativeTubeParam_mem_puncturedTube K x) j
  have hevAt := hev (⟨nativeTubeParam K x, nativeTubeConeVectorField K nu j (nativeTubeParam K x)⟩ :
      TangentBundle (𝓡 3) (Complement K))
  have hcomp := hevAt.comp (nativeTubeParam K x) hv
  have hG : ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ G (nativeTubeParam K x) := hcomp
  rw [he]
  change nativeTubeCoefficientDerivative K nu A hA (G ∘ nativeTubeParam K) x i =
    hilbertNativeAdjointConnection (𝓡 3) A hA G (nativeTubeParam K x)
      (nativeTubeConeVectorField K nu i (nativeTubeParam K x))
  rw [nativeTubeConeVectorField_param]
  exact
    nativeTubeHilbertConnection_pullback_frame K nu A hA G x
      (hG.mdifferentiableAt (by simp)) i

/-- The real native reference commutators on any source coefficient represented
by an actual smooth section germ. All curvature and frame inputs are supplied. -/
theorem nativeTubeReferenceDerivative_commutators_germ (K : Representative) (nu omega : ℝ)
    (σ : Complement K → HilbertSU2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hfg : (σ ∘ nativeTubeParam K) =ᶠ[𝓝 x] f) (hx : ‖x.1.2‖ < innerRadius K) :
    let D := nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega)
    D (fun y => D f y 1) x 0 = D (fun y => D f y 0) x 1 ∧
      D (fun y => D f y 2) x 0 = D (fun y => D f y 0) x 2 ∧
      D (fun y => D f y 2) x 1 - D (fun y => D f y 1) x 2 = -‖x.1.2‖⁻¹ • D f x 2 := by
  let A := referenceConnection K omega
  have hA := referenceConnection_mem_su2 K omega
  have hreg := referenceConnection_contMDiff K omega
  have hp := nativeTubeParam_mem_puncturedTube K x
  have hr : ‖(tubeInverse K (nativeTubeParam K x)).2‖ < innerRadius K := by
    simpa only [tubeInverse_nativeTubeParam] using hx
  have h := nativeReferenceFrameDerivative_commutators_on_tube K nu omega σ hσ.contMDiffOn hp hr
  have htw (i j : Fin 3) := nativeTubeCoefficientDerivative_twice_pullback K nu A hA hreg σ hσ x i j
  have hg (i j : Fin 3) := nativeTubeCoefficientDerivative_twice_congr_germ K nu A hA hfg i j
  have hd := nativeTubeCoefficientDerivative_congr_germ K nu A hA hfg 2
  have hpull := nativeTubeHilbertConnection_pullback_frame K nu A hA σ x
    (hσ.mdifferentiable (by simp) _) 2
  change nativeReferenceFrameDerivative K nu omega
      (fun q => nativeReferenceFrameDerivative K nu omega σ q 1) (nativeTubeParam K x) 0 = _ ∧ _ at h
  dsimp only at ⊢
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = _ := (hg 0 1).symm
      _ = _ := htw 0 1
      _ = _ := h.1
      _ = _ := (htw 1 0).symm
      _ = _ := hg 1 0
  · calc
      _ = _ := (hg 0 2).symm
      _ = _ := htw 0 2
      _ = _ := h.2.1
      _ = _ := (htw 2 0).symm
      _ = _ := hg 2 0
  · rw [← hg 1 2, ← hg 2 1, htw 1 2, htw 2 1]
    change nativeReferenceFrameDerivative K nu omega
      (fun q => nativeReferenceFrameDerivative K nu omega σ q 2) (nativeTubeParam K x) 1 -
      nativeReferenceFrameDerivative K nu omega
      (fun q => nativeReferenceFrameDerivative K nu omega σ q 1) (nativeTubeParam K x) 2 = _
    rw [h.2.2, tubeInverse_nativeTubeParam]
    congr 1
    simpa only [nativeReferenceFrameDerivative, A, nativeTubeConeVectorField_param] using
      hpull.symm.trans hd

/-- The literal smooth extended field supplies every coefficient germ used
by the source curvature calculation. No added coefficient hypothesis remains. -/
theorem nativeExtendedPolar_commutators (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let f := nativeExtendedTubeCoefficients K nu u
    let D := nativePolarFourDerivative K nu (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega)
    D (fun y => D f y 1) x 0 = D (fun y => D f y 0) x 1 ∧
      D (fun y => D f y 2) x 0 = D (fun y => D f y 0) x 2 ∧
      D (fun y => D f y 2) x 1 - D (fun y => D f y 1) x 2 = -‖x.1.2‖⁻¹ • D f x 2 := by
  have hp := nativeTubeParam_mem_puncturedTube K x
  have hr : ‖(tubeInverse K (nativeTubeParam K x)).2‖ < innerRadius K := by
    simpa only [tubeInverse_nativeTubeParam] using hx
  have hj (j : Fin 4) := nativeExtendedComplementCoefficient_contMDiffOn K nu u j
  let σ (j : Fin 4) := nativeCollarCoefficientExtension K (nativeExtendedComplementCoefficient K nu u j)
  have hs (j : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (σ j) :=
    nativeCollarCoefficientExtension_contMDiff K _ (hj j)
  have hg (j : Fin 4) : (σ j ∘ nativeTubeParam K) =ᶠ[𝓝 x]
      (fun y => nativeExtendedTubeCoefficients K nu u y j) := by
    have h := (nativeCollarCoefficientExtension_germ K
      (nativeExtendedComplementCoefficient K nu u j) hp hr).comp_tendsto
        (nativeTubeParam_contMDiff K).continuous.continuousAt
    filter_upwards [h] with y hy
    exact hy.trans (nativeExtendedComplementCoefficient_param K nu u j y)
  have hc (j : Fin 4) := nativeTubeReferenceDerivative_commutators_germ K nu omega
    (σ j) (hs j) (fun y => nativeExtendedTubeCoefficients K nu u y j) x (hg j) hx
  refine ⟨?_, ?_, ?_⟩
  · ext j
    exact (hc j).1
  · ext j
    exact (hc j).2.1
  · ext j
    exact (hc j).2.2

end KnotHolonomy.Dots.Development.FixedConeBridge
