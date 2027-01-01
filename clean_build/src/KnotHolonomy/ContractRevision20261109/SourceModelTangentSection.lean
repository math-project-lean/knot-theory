import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! A constant model vector gives a smooth tangent section for the actual
model with corners. The product/self charted-space identification is
explicit; a half-space is never replaced by a boundaryless manifold. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceModelTangentSection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

theorem model_constant_tangent_smooth (v : E) :
    ContMDiff I I.tangent ∞ (fun z : H => (⟨z,v⟩ : TangentBundle I H)) := by
  change ContMDiff I I.tangent ∞
    ((tangentBundleModelSpaceHomeomorph I).symm ∘ (fun z : H => ((z,v) : ModelProd H E)))
  apply ContMDiff.comp (I' := I.tangent)
  · exact contMDiff_tangentBundleModelSpaceHomeomorph_symm
  · convert! ((contMDiff_id (I := I) (M := H)).prodMk
      (contMDiff_const (I := I) (I' := 𝓘(ℝ,E)) (c := v)))
    rw [chartedSpaceSelf_prod]
    rfl

#print axioms model_constant_tangent_smooth
end KnotHolonomy.ContractRevision20261109.SourceModelTangentSection
