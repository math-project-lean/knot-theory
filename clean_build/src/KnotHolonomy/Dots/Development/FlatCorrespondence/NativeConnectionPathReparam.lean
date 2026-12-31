import KnotHolonomy.Dots.Development.SphereIntegration.NativeConnectionPath

/-! The actual shared real-time path carrier receives an open-interval family
only through an explicitly smooth map into that native parameter manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Genuine parameter composition in the existing NativeConnectionPath;
the range and joint regularity premises refer to the actual supplied forms. -/
def nativeConnectionPath_reparam (K : Representative) (S : TopologicalSpace.Opens ℝ)
    (A : S → TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ t x v, A t x v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × S => A z.2 z.1.proj z.1.2))
    (χ : ℝ → S) (hχ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ) : NativeConnectionPath K := by
  refine ⟨fun t => A (χ t), (fun t => hA (χ t)), ?_⟩
  have hp : ContMDiff nativePathEvaluationModel ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × TangentBundle (𝓡 3) (Complement K) => (z.2, χ z.1)) :=
    contMDiff_snd.prodMk (hχ.comp contMDiff_fst)
  exact hreg.comp hp

end KnotHolonomy.Dots.Development.FlatCorrespondence
