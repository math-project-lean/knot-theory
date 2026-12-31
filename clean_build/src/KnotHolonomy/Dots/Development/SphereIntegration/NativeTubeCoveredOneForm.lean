import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredConnection

/-! Genuine smooth pulled native one-forms and their full moving-frame coefficients on the cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal covector pullback through the genuine covered tube differential. -/
def nativeTubeCoveredOneForm (K : Representative) (n : ℕ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (x : nativeTubeSourceOpen K) : TangentSpace sourceModel x →L[ℝ] V :=
  (α (nativeTubeCoveredParam K n x)).comp
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x)

/-- This is an actual C∞ Hom-section on the original source manifold structure. -/
def nativeTubeCoveredSmoothOneForm (K : Representative) (n : ℕ) (α : ConeSmoothOneForm K V) :
    ContMDiffSection sourceModel ((E1 × E2) →L[ℝ] V) ∞
      (fun x : nativeTubeSourceOpen K => TangentSpace sourceModel x →L[ℝ] V) := by
  refine ⟨nativeTubeCoveredOneForm K n α, tangentForm_section_contMDiff_of_evaluation sourceModel _ ?_⟩
  have he : ContMDiff (𝓡 3).tangent 𝓘(ℝ, V) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => α z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff α z)).2
  exact he.comp ((nativeTubeCoveredParam_contMDiff K n).contMDiff_tangentMap (m := ∞) (by simp))

/-- Actual covered one-form polar coefficient, including the true longitudinal normalization. -/
def nativeTubeCoveredCoefficient (K : Representative) (n : ℕ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (j : Fin 3) (x : nativeTubeSourceOpen K) : V :=
  nativeTubeCoveredOneForm K n α x (nativeTubeSourceConeFrame K 1 x j)

theorem nativeTubeCoveredCoefficient_apply (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (j : Fin 3) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCoefficient K n α j x =
      α (nativeTubeCoveredParam K n x) (nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) j) := by
  rw [nativeTubeCoveredCoefficient, nativeTubeCoveredOneForm, ContinuousLinearMap.comp_apply,
    nativeTubeCoveredParam_frame K hn]

theorem nativeTubeCoveredCoefficient_eq_comp (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (j : Fin 3) :
    nativeTubeCoveredCoefficient K n α j =
      (fun p => α p (nativeTubeConeVectorField K (n : ℝ) j p)) ∘ nativeTubeCoveredParam K n := by
  funext x
  rw [nativeTubeCoveredCoefficient_apply K hn]
  change _ = α (nativeTubeCoveredParam K n x)
    (nativeTubeConeVectorField K (n : ℝ) j (nativeTubeParam K (nativeTubeSourceCover K n x)))
  rw [nativeTubeConeVectorField_param]

theorem nativeTubeCoveredCoefficient_contMDiff (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (α : ConeSmoothOneForm K V) (j : Fin 3) :
    ContMDiff sourceModel 𝓘(ℝ, V) ∞ (nativeTubeCoveredCoefficient K n α j) := by
  rw [nativeTubeCoveredCoefficient_eq_comp K hn]
  intro x
  exact (nativeTubeOneFormContraction_contMDiffAt K (n : ℝ) α
    (nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)) j).comp x
      (nativeTubeCoveredParam_contMDiff K n x)

/-- Exact covered connection derivative of the actual moving one-form coefficient. -/
theorem nativeTubeCoveredDerivative_oneForm (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) (x : nativeTubeSourceOpen K) (i j : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α j) x i =
      hilbertNativeAdjointConnection (𝓡 3) A hA
        (fun p => α p (nativeTubeConeVectorField K (n : ℝ) j p))
        (nativeTubeCoveredParam K n x) (nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) i) := by
  rw [nativeTubeCoveredCoefficient_eq_comp K hn]
  exact nativeTubeCoveredDerivative_pullback K hn A hA _ x
    ((nativeTubeOneFormContraction_contMDiffAt K (n : ℝ) α
      (nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)) j).mdifferentiableAt (by simp)) i

theorem nativeTubeCoveredDerivative_section (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (σ : ConeSmoothSection K HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x i =
      hilbertNativeAdjointConnection (𝓡 3) A hA σ (nativeTubeCoveredParam K n x)
        (nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) i) := by
  exact nativeTubeCoveredDerivative_pullback K hn A hA _ x
    (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff).mdifferentiable (by simp) _) i

end KnotHolonomy.Dots.Development.SphereIntegration
