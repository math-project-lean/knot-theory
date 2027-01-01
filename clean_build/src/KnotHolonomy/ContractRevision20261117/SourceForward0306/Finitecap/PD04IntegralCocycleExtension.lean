import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RelativeDegreeProjective
noncomputable section
set_option autoImplicit false
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {R P Q T : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
private theorem split_kernel_projection {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Projective R N]
    (D : M →ₗ[R] N) (s : Surjective D) : ∃ pr : M →ₗ[R] D.ker, pr.comp D.ker.subtype = LinearMap.id := by
  obtain ⟨L,hL⟩ := Module.projective_lifting_property D (LinearMap.id : N →ₗ[R] N) s
  let sub := (LinearMap.id : M →ₗ[R] M) - L.comp D
  have z (x) : sub x ∈ D.ker := by
    change D (x-L (D x)) = 0
    rw [map_sub,show D (L (D x)) = D x from LinearMap.congr_fun hL _,sub_self]
  refine ⟨sub.codRestrict D.ker z,?_⟩
  ext x; change x.val - L (D x.val) = x.val
  rw [LinearMap.mem_ker.mp x.property,map_zero,sub_zero]
theorem integral_cycle_functional_extension [Module.Projective R Q] [Module.Projective R T] (d₂ : P →ₗ[R] Q) (d₁ : Q →ₗ[R] T)
    (sq : d₁.comp d₂ = 0) (s : Surjective d₁) (ex : ∀ v ∈ d₁.ker, ∃ w,d₂ w = v) (φ : d₂.ker →ₗ[R] R) :
    ∃ L : P →ₗ[R] R, ∀ w : d₂.ker, L w.val = φ w := by
  obtain ⟨pr,hpr⟩ := split_kernel_projection d₁ s
  letI := Module.Projective.of_split d₁.ker.subtype pr hpr
  let A := d₂.codRestrict d₁.ker (fun x => LinearMap.congr_fun sq x)
  have sa : Surjective A := by intro v; obtain ⟨w,hw⟩ := ex v v.property; exact ⟨w,Subtype.ext hw⟩
  obtain ⟨r,hr⟩ := split_kernel_projection A sa
  have k : A.ker ≤ d₂.ker := fun x hx => congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  let h := Submodule.inclusion k
  refine ⟨φ.comp (h.comp r),fun w => ?_⟩
  have z : w.val ∈ A.ker := Subtype.ext (LinearMap.mem_ker.mp w.property)
  have q := LinearMap.congr_fun hr (⟨w.val,z⟩ : A.ker)
  change φ (h (r w.val)) = φ w
  apply congrArg φ; apply Subtype.ext
  exact congrArg (fun y : A.ker => y.val) q
#print axioms integral_cycle_functional_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
