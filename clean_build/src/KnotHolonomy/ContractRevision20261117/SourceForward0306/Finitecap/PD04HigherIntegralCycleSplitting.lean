import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralCocycleExtension
noncomputable section
set_option autoImplicit false
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {R M N T : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]
theorem kernel_split_of_range_projective [Module.Projective R M] (d : M →ₗ[R] N) [Module.Projective R d.range] :
    Module.Projective R d.ker ∧ ∃ pr : M →ₗ[R] d.ker, pr.comp d.ker.subtype = LinearMap.id := by
  obtain ⟨L,hL⟩ := Module.projective_lifting_property d.rangeRestrict (LinearMap.id : d.range →ₗ[R] d.range) (by rintro ⟨v,w,rfl⟩;exact ⟨w,rfl⟩)
  let sub := (LinearMap.id : M →ₗ[R] M) - L.comp d.rangeRestrict
  have z (x) : sub x ∈ d.ker := by
    change d (x-L (d.rangeRestrict x)) = 0
    have e := congrArg (fun y : d.range => y.val) (LinearMap.congr_fun hL (d.rangeRestrict x))
    change d (L (d.rangeRestrict x)) = d x at e;rw [map_sub,e,sub_self]
  let pr := sub.codRestrict d.ker z
  have eq : pr.comp d.ker.subtype = LinearMap.id := by ext x;change x.val-L (d.rangeRestrict x.val) = x.val;rw [show d.rangeRestrict x.val = 0 from Subtype.ext x.property,map_zero,sub_zero]
  exact ⟨Module.Projective.of_split d.ker.subtype pr eq,pr,eq⟩
theorem projective_range_step [Module.Projective R N] (d : M →ₗ[R] N) (g : N →ₗ[R] T) [Module.Projective R g.range]
    (eq : d.range = g.ker) : Module.Projective R d.range := eq ▸ (kernel_split_of_range_projective g).1
#print axioms projective_range_step
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
