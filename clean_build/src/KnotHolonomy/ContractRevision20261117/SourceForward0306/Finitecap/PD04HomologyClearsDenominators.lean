import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyCriterion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def Clears {P Q : ModuleCat ℤ} (f : P ⟶ Q) := ∀ y : Q,∃ m : ℕ,0 < m ∧ ∃ x : P,m • y = f.hom x
def TorsionKernel {P Q : ModuleCat ℤ} (f : P ⟶ Q) := ∀ x : P, f.hom x=0 → ∃ m : ℕ,0<m ∧ m • x=0
variable {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
theorem clears_homology (d2 : Clears φ.τ₂) (k3 : TorsionKernel φ.τ₃) : Clears (ShortComplex.homologyMap φ) := by
  intro y
  obtain ⟨u,rfl⟩ := moduleHomologyClass_surjective T y
  obtain ⟨m,hm,x,hx⟩ := d2 u.val
  have hu : T.g.hom u.val = 0 := u.property
  have z : φ.τ₃.hom (S.g.hom x) = 0 := by
    rw [show φ.τ₃.hom (S.g.hom x) = T.g.hom (φ.τ₂.hom x) from (ConcreteCategory.congr_hom φ.comm₂₃ x).symm,
      ← hx,map_nsmul,hu,smul_zero]
  obtain ⟨l,hl,hh⟩ := k3 _ z
  let w : S.g.hom.ker := ⟨l • x,by change S.g.hom (l • x) = 0; rw [map_nsmul,hh]⟩
  refine ⟨l*m,Nat.mul_pos hl hm,moduleHomologyClass S w,?_⟩
  rw [moduleHomologyClass_map,← map_nsmul]
  apply congrArg (moduleHomologyClass T)
  apply Subtype.ext
  change (l*m) • u.val = φ.τ₂.hom (l • x)
  rw [map_nsmul,mul_smul,hx]
theorem torsion_kernel_homology (d1 : Clears φ.τ₁) (k2 : TorsionKernel φ.τ₂) : TorsionKernel (ShortComplex.homologyMap φ) := by
  intro y
  obtain ⟨u,rfl⟩ := moduleHomologyClass_surjective S y
  intro eq
  rw [moduleHomologyClass_map] at eq
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_zero_iff T _).mp eq
  obtain ⟨m,hm,a,ha⟩ := d1 b
  have h : φ.τ₂.hom (m • u.val - S.f.hom a) = 0 := by
    rw [map_sub,map_nsmul,sub_eq_zero]
    change m • (moduleCycleMap φ u).val = _
    rw [← hb,← map_nsmul,ha]
    exact ConcreteCategory.congr_hom φ.comm₁₂ a
  obtain ⟨l,hl,hh⟩ := k2 _ h
  refine ⟨l*m,Nat.mul_pos hl hm,?_⟩
  rw [← map_nsmul]
  apply (moduleHomologyClass_eq_zero_iff S _).mpr
  refine ⟨l • a,?_⟩
  change S.f.hom (l • a) = (l*m) • u.val
  rw [map_nsmul,mul_smul]
  rw [smul_sub,sub_eq_zero] at hh
  exact hh.symm
#print axioms clears_homology
#print axioms torsion_kernel_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
