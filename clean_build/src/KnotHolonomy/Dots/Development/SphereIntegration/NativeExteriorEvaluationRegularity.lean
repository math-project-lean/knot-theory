import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Fresh genuine smooth evaluation of the original native covariant exterior
derivative. The proof uses its Koszul formula on actual smooth vector fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set NormedSpace FiberBundle
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [∀ p, TopologicalSpace (V p)] [∀ p, IsTopologicalAddGroup (V p)]
  [∀ p, ContinuousSMul ℝ (V p)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Evaluation of the original smooth Hom section on a genuine smooth field. -/
def nativeOneFormAppliedSection
    (α : ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p))
    (X : (p : M) → TangentSpace I p)
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M))) :
    ContMDiffSection I F ∞ V :=
  ⟨fun p => α p (X p), (nativeSmoothOneForm_evaluation_contMDiff α).comp hX⟩

@[simp] theorem nativeOneFormAppliedSection_apply
    (α : ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p))
    (X : (p : M) → TangentSpace I p)
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M))) (p : M) :
    nativeOneFormAppliedSection α X hX p = α p (X p) := rfl

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Native D1 is smooth when evaluated on arbitrary actual smooth vector fields. -/
theorem nativeSmoothD1_evaluation_contMDiff (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p))
    (X Y : (p : M) → TangentSpace I p)
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨p, nativeSmoothD1 cov α p (X p) (Y p)⟩ : TotalSpace F V)) := by
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hbr : ContMDiff I I.tangent ∞
      (fun p => (⟨p, VectorField.mlieBracket I X Y p⟩ : TangentBundle I M)) := by
    intro p
    exact (hX p).mlieBracket_vectorField (hY p) (by simp)
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨p, cov (nativeOneFormAppliedSection α Y hY) p (X p)⟩ : TotalSpace F V)) :=
    (nativeSmoothOneForm_evaluation_contMDiff (nativeSmoothD0 cov hcov
      (nativeOneFormAppliedSection α Y hY))).comp hX
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨p, cov (nativeOneFormAppliedSection α X hX) p (Y p)⟩ : TotalSpace F V)) :=
    (nativeSmoothOneForm_evaluation_contMDiff (nativeSmoothD0 cov hcov
      (nativeOneFormAppliedSection α X hX))).comp hY
  have h3 := (nativeSmoothOneForm_evaluation_contMDiff α).comp hbr
  have hh := (h1.sub_section h2).sub_section h3
  convert hh using 1
  funext p
  congr 1
  exact nativeCovariantExteriorDerivative_apply cov α
    ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp))
    ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))

end KnotHolonomy.Dots.Development.SphereIntegration
