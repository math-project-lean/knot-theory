import FiniteDeckOrbitDistance
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w
variable {M:Type u} {P:Type v} {Y:Type w} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Y]

theorem openChartLiftSource (π:M→P) (pc:Continuous π) (po:IsOpenMap π) (ps:Surjective π) (j:Y→P) (je:IsOpenEmbedding j):
    IsOpen (π ⁻¹' range j) ∧ ∃ F:(π ⁻¹' range j)→Y,Continuous F ∧ IsOpenMap F ∧ Surjective F ∧ ∀ a,j (F a)=π a.val:=by
  let V:=π ⁻¹' range j
  have ov:IsOpen V:=je.isOpen_range.preimage pc
  let k : V → (Set.range j) := fun a=>⟨π a.val,a.property⟩
  let H:=je.isEmbedding.toHomeomorph
  let F:=H.symm ∘ k
  have post:∀a:V,j (F a)=π a.val:=by intro a;exact congrArg Subtype.val (H.apply_symm_apply (k a))
  have op:IsOpenMap F:=by
    intro U ou
    have eq:F '' U=j ⁻¹' (π '' (Subtype.val '' U)):=by
      ext y
      constructor
      · rintro ⟨a,ha,rfl⟩;exact ⟨a.val,⟨a,ha,rfl⟩,(post a).symm⟩
      · rintro ⟨_,⟨a,ha,rfl⟩,hb⟩;exact ⟨a,ha,je.injective ((post a).trans hb)⟩
    rw [eq]
    exact (po _ (ov.isOpenEmbedding_subtypeVal.isOpenMap _ ou)).preimage je.continuous
  have sur:Surjective F:=by
    intro y
    obtain ⟨a,ha⟩:=ps (j y)
    let b:V:=⟨a,⟨y,ha.symm⟩⟩
    exact ⟨b,je.injective ((post b).trans ha)⟩
  exact ⟨ov,F,H.symm.continuous.comp ((pc.comp continuous_subtype_val).subtype_mk _),op,sur,post⟩

#print axioms openChartLiftSource
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
