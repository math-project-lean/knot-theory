import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoverCovector
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoefficientPullback

/-! The unchanged original connection pulled through the genuine source cover and tube map. -/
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

/-- Literal covered map into the unchanged actual knot complement. -/
def nativeTubeCoveredParam (K : Representative) (n : ℕ) : nativeTubeSourceOpen K → Complement K :=
  nativeTubeParam K ∘ nativeTubeSourceCover K n

theorem nativeTubeCoveredParam_contMDiff (K : Representative) (n : ℕ) :
    ContMDiff sourceModel (𝓡 3) ∞ (nativeTubeCoveredParam K n) :=
  (nativeTubeParam_contMDiff K).comp (nativeTubeSourceCover_contMDiff K n)

/-- Exact full differential on the normalized source frame. -/
theorem nativeTubeCoveredParam_frame (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x (nativeTubeSourceConeFrame K 1 x i) =
      nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) i := by
  rw [nativeTubeCoveredParam, mfderiv_comp x
    ((nativeTubeParam_contMDiff K).mdifferentiable (by simp) _)
    ((nativeTubeSourceCover_contMDiff K n).mdifferentiable (by simp) x)]
  change mfderiv sourceModel (𝓡 3) (nativeTubeParam K) (nativeTubeSourceCover K n x)
    (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x (nativeTubeSourceConeFrame K 1 x i)) = _
  rw [nativeTubeSourceCover_frame K hn, nativeTubeSourceConeFrame_pushforward]

/-- Canonical manifold pullback of the original matrix one-form, along the literal composite map. -/
def nativeTubeCoveredMatrix (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K) :=
  manifoldPullback sourceModel (𝓡 3) A (nativeTubeCoveredParam K n)

theorem nativeTubeCoveredMatrix_su2 (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (x : nativeTubeSourceOpen K) (u : TangentSpace sourceModel x) :
    nativeTubeCoveredMatrix K n A x u ∈ su2 :=
  hA (nativeTubeCoveredParam K n x) (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x u)

/-- Functorial equality with the already proved genuine source connection pullback. -/
theorem nativeTubeCoveredMatrix_eq_iterated (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    nativeTubeCoveredMatrix K n A =
      manifoldPullback sourceModel sourceModel (nativeTubeMatrixPullback K A) (nativeTubeSourceCover K n) := by
  funext x
  ext u
  simp only [nativeTubeCoveredMatrix, manifoldPullback_apply, nativeTubeCoveredParam]
  rw [mfderiv_comp x ((nativeTubeParam_contMDiff K).mdifferentiable (by simp) _)
    ((nativeTubeSourceCover_contMDiff K n).mdifferentiable (by simp) x)]
  rfl

/-- Smoothness is obtained from the actual original tangent evaluation and genuine tangent map. -/
theorem nativeTubeCoveredMatrix_contMDiff (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    ContMDiff sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel (nativeTubeSourceOpen K) => nativeTubeCoveredMatrix K n A z.proj z.2) :=
  hreg.comp ((nativeTubeCoveredParam_contMDiff K n).contMDiff_tangentMap (m := ∞) (by simp))

theorem nativeTubeCoveredConnection_contMDiff (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
        (nativeTubeCoveredMatrix_su2 K n A hA)) ∞ :=
  hilbertNativeAdjointConnection_contMDiff sourceModel _ _ (nativeTubeCoveredMatrix_contMDiff K n A hreg)

/-- The genuine native connection intertwines on actually differentiable coefficients. -/
theorem nativeTubeCoveredConnection_pullback (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : Complement K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) f (nativeTubeCoveredParam K n x))
    (u : TangentSpace sourceModel x) :
    hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
      (nativeTubeCoveredMatrix_su2 K n A hA) (f ∘ nativeTubeCoveredParam K n) x u =
      hilbertNativeAdjointConnection (𝓡 3) A hA f (nativeTubeCoveredParam K n x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x u) := by
  rw [hilbertNativeAdjointConnection_apply, hilbertNativeAdjointConnection_apply,
    mvfderiv_comp x hf ((nativeTubeCoveredParam_contMDiff K n).mdifferentiable (by simp) x)]
  rfl

/-- Actual covered principal/gauge derivative in the source Euclidean polar frame. -/
def nativeTubeCoveredDerivative (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) : HilbertSU2 :=
  hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
    (nativeTubeCoveredMatrix_su2 K n A hA) f x (nativeTubeSourceConeFrame K 1 x i)

theorem nativeTubeCoveredDerivative_pullback (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : Complement K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) f (nativeTubeCoveredParam K n x)) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (f ∘ nativeTubeCoveredParam K n) x i =
      hilbertNativeAdjointConnection (𝓡 3) A hA f (nativeTubeCoveredParam K n x)
        (nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) i) := by
  rw [nativeTubeCoveredDerivative, nativeTubeCoveredConnection_pullback K n A hA f x hf,
    nativeTubeCoveredParam_frame K hn]

end KnotHolonomy.Dots.Development.SphereIntegration
