import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSourcePullback
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeCovariantPointwise

/-! Actual smooth coefficient functions and the original-A covariant derivatives on the open source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Components of the genuine pulled covector in the genuine source frame. -/
def nativeTubeOneFormCoefficient (K : Representative) (nu : ℝ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (j : Fin 3)
    (x : nativeTubeSourceOpen K) : V :=
  nativeTubeOneFormPullback K α x (nativeTubeSourceConeFrame K nu x j)

theorem nativeTubeOneFormCoefficient_eq_comp (K : Representative) (nu : ℝ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (j : Fin 3) :
    nativeTubeOneFormCoefficient K nu α j =
      (fun p => α p (nativeTubeConeVectorField K nu j p)) ∘ nativeTubeParam K := by
  funext x
  rw [Function.comp_apply, nativeTubeConeVectorField_param]
  exact nativeTubeOneFormPullback_frame K nu α x j

/-- The native moving-frame contraction is genuinely smooth at every tube point. -/
theorem nativeTubeOneFormContraction_contMDiffAt (K : Representative) (nu : ℝ)
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K) (j : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞
      (fun q => α q (nativeTubeConeVectorField K nu j q)) p :=
  (contMDiffAt_trivial_section_iff (𝓡 3) V _ p).mp
    (coneOneFormApplied_contMDiffAt K α _ p (nativeTubeConeVectorField_contMDiffAt K nu hp j))

/-- The pulled coefficient is C∞ on its actual punctured open manifold source. -/
theorem nativeTubeOneFormCoefficient_contMDiff (K : Representative) (nu : ℝ)
    (α : ConeSmoothOneForm K V) (j : Fin 3) :
    ContMDiff sourceModel 𝓘(ℝ, V) ∞ (nativeTubeOneFormCoefficient K nu α j) := by
  rw [nativeTubeOneFormCoefficient_eq_comp]
  intro x
  exact (nativeTubeOneFormContraction_contMDiffAt K nu α
    (nativeTubeParam_mem_puncturedTube K x) j).comp x (nativeTubeParam_contMDiff K x)

/-- The existing native connection of the actual pulled A, evaluated in the source frame. -/
def nativeTubeCoefficientDerivative (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) : HilbertSU2 :=
  hilbertNativeAdjointConnection sourceModel (nativeTubeMatrixPullback K A)
    (nativeTubeMatrixPullback_su2 K A hA) f x (nativeTubeSourceConeFrame K nu x i)

/-- Its principal derivative and the unchanged original connection coefficient are explicit. -/
theorem nativeTubeCoefficientDerivative_apply (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeCoefficientDerivative K nu A hA f x i =
      mvfderiv sourceModel f x (nativeTubeSourceConeFrame K nu x i) +
      adjoint (tangentFormToSU2 (𝓡 3) A hA (nativeTubeParam K x)
        (nativeTubeConeFrame K nu x i)) (f x) := by
  rw [nativeTubeCoefficientDerivative, hilbertNativeAdjointConnection_apply]
  congr 2
  apply congrArg adjoint
  apply Subtype.ext
  exact nativeTubeOneFormPullback_frame K nu A x i

/-- Exact derivative transport for genuine one-form coefficients, including their frame variation. -/
theorem nativeTubeCoefficientDerivative_oneForm (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) (x : nativeTubeSourceOpen K) (i j : Fin 3) :
    nativeTubeCoefficientDerivative K nu A hA (nativeTubeOneFormCoefficient K nu α j) x i =
      hilbertNativeAdjointConnection (𝓡 3) A hA
        (fun q => α q (nativeTubeConeVectorField K nu j q))
        (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) := by
  rw [nativeTubeOneFormCoefficient_eq_comp]
  exact nativeTubeHilbertConnection_pullback_frame K nu A hA _ x
    ((nativeTubeOneFormContraction_contMDiffAt K nu α
      (nativeTubeParam_mem_puncturedTube K x) j).mdifferentiableAt (by simp)) i

/-- Exact derivative transport for an actual smooth gauge section. -/
theorem nativeTubeCoefficientDerivative_section (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (σ : ConeSmoothSection K HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeCoefficientDerivative K nu A hA (σ ∘ nativeTubeParam K) x i =
      hilbertNativeAdjointConnection (𝓡 3) A hA σ (nativeTubeParam K x)
        (nativeTubeConeFrame K nu x i) := by
  exact nativeTubeHilbertConnection_pullback_frame K nu A hA _ x
    (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff).mdifferentiable (by simp) _) i

end KnotHolonomy.Dots.Development.SphereIntegration
