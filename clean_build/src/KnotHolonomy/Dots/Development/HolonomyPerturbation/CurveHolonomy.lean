import KnotHolonomy.Dots.Development.HolonomyPerturbation.GlobalTransport
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePathTransport
import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementRegularity

/-!
# Actual nonflat holonomy of smooth curves in the original complement

The coefficient uses the original tangent-form carrier and genuine manifold
curve tangent. Smooth tangent evaluation proves continuity; transport existence
has already been constructed without any flatness hypothesis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

section Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The literal coefficient of the existing tangent form along a real curve. -/
def curveCoefficient (A : TangentMatrixForm J (M := M)) (γ : ℝ → M) (t : ℝ) : Matrix2 :=
  A (γ t) (realCurveTangent J γ t)

/-- Genuine smoothness follows by the actual tangent map, evaluated on the
canonical constant unit tangent of the real line. -/
theorem curveCoefficient_contDiff [IsManifold J ∞ M]
    (A : TangentMatrixForm J (M := M))
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) :
    ContDiff ℝ ∞ (curveCoefficient J A γ) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨t, (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1⟩ :
        TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have ht := hγ.contMDiff_tangentMap (m := ∞) (by simp)
  exact (hA.comp (ht.comp hu)).contDiff

/-- Actual compact-time coefficient path of a genuine smooth tangent form. -/
def curveCoefficientPath [IsManifold J ∞ M]
    (A : TangentMatrixForm J (M := M))
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) : MatrixTimePath :=
  ⟨fun t => curveCoefficient J A γ t,
    (curveCoefficient_contDiff J A hA γ hγ).continuous.comp continuous_subtype_val⟩

@[simp] theorem curveCoefficientPath_apply [IsManifold J ∞ M]
    (A : TangentMatrixForm J (M := M))
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (t : I) :
    curveCoefficientPath J A hA γ hγ t = A (γ t) (realCurveTangent J γ t) := rfl

/-- Full-SU2 endpoint of the actual nonflat curve, using no homotopy class. -/
def curveHolonomy [IsManifold J ∞ M]
    (A : TangentMatrixForm J (M := M)) (hsu : ∀ p u, A p u ∈ su2)
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) : SU2 :=
  nonflatMatrixHolonomy (curveCoefficientPath J A hA γ hγ)
    (fun t => hsu (γ t) (realCurveTangent J γ t))

/-- The real trace of actual full-SU2 curve transport. Gauge invariance requires
closed endpoints and is proved separately, rather than included as a field. -/
def curveTrace [IsManifold J ∞ M]
    (A : TangentMatrixForm J (M := M)) (hsu : ∀ p u, A p u ∈ su2)
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) : ℝ :=
  (Matrix.trace (curveHolonomy J A hsu hA γ hγ : Matrix2)).re

end Manifold

/-- Specialization to the unchanged genuine knot complement and original
smooth su2 tangent form. No flatness, regularity or critical-point input occurs. -/
def complementLoopHolonomy (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hsu : ∀ p u, A p u ∈ su2)
    (hA : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (γ : ℝ → Complement K) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (_hclosed : γ 1 = γ 0) : SU2 :=
  curveHolonomy (𝓡 3) A hsu hA γ hγ

/-- The actual nonflat trace observable on the original connection-form carrier. -/
def complementLoopTrace (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hsu : ∀ p u, A p u ∈ su2)
    (hA : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (γ : ℝ → Complement K) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hclosed : γ 1 = γ 0) : ℝ :=
  (Matrix.trace (complementLoopHolonomy K A hsu hA γ hγ hclosed : Matrix2)).re

end KnotHolonomy.Dots.Development.HolonomyPerturbation
