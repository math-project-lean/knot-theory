import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDeckCovector
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows

/-! Actual deck naturality of the original pulled connection, for arbitrary
differentiable cover coefficients rather than only descended fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Literal naturality of the actual pulled original matrix one-form. -/
theorem nativeTubeCoveredMatrix_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    nativeTubeCoveredMatrix K n A (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) = nativeTubeCoveredMatrix K n A x v := by
  change A (nativeTubeCoveredParam K n (nativeDeckRotation K c x))
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v)) = _
  rw [nativeTubeCoveredParam_mfderiv_deck K n c hc x v,nativeTubeCoveredParam_deck K n c hc x]
  rfl

/-- Genuine covariant chain rule under an actual deck map, retaining the
original connection and explicit differentiability of the arbitrary test. -/
theorem nativeTubeCoveredConnection_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (f : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,HilbertSU2) f (nativeDeckRotation K c x))
    (v : TangentSpace sourceModel x) :
    hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
      (nativeTubeCoveredMatrix_su2 K n A hA) (f ∘ nativeDeckRotation K c) x v =
    hilbertNativeAdjointConnection sourceModel (nativeTubeCoveredMatrix K n A)
      (nativeTubeCoveredMatrix_su2 K n A hA) f (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) := by
  have hconn : tangentFormToSU2 sourceModel (nativeTubeCoveredMatrix K n A)
      (nativeTubeCoveredMatrix_su2 K n A hA) (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) =
    tangentFormToSU2 sourceModel (nativeTubeCoveredMatrix K n A)
      (nativeTubeCoveredMatrix_su2 K n A hA) x v := by
    apply Subtype.ext
    exact nativeTubeCoveredMatrix_deck K n c hc A x v
  rw [hilbertNativeAdjointConnection_apply,hilbertNativeAdjointConnection_apply,
    mvfderiv_comp x hf ((nativeDeckRotation_contMDiff K c).mdifferentiable (by simp) x),hconn]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
