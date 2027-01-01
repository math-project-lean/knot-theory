import KnotHolonomy.ContractRevision20261109.SourceSubgroupCovering
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Actual fibres of the based-path quotient by ker(phi), with explicit class
convention. A class of g^{-1} acting on a chosen actual lift has coordinate
phi(g). Thus inverse-prepending in the universal-cover action is respected.
These are equivalences of the literal projection fibres, not merely a
cardinality of an unrelated abstract group quotient.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function

namespace KnotHolonomy.ContractRevision20261109.SourceSubgroupFiberCoordinates
open TauCeti TauCeti.UniversalCover
variable {X C : Type*} [TopologicalSpace X] [Group C] (x₀ : X)
variable (φ : FundamentalGroup X x₀ →* C) (e₀ : UniversalCover x₀)

abbrev SubgroupProjectionFiber :=
  (subgroupQuotientProj x₀ φ.ker) ⁻¹' {e₀.proj}

def inverseOrbitFiberPoint (g : FundamentalGroup X x₀) : SubgroupProjectionFiber x₀ φ e₀ :=
  ⟨subgroupQuotientMap x₀ φ.ker (g⁻¹ • e₀),rfl⟩

theorem inverseOrbitFiberPoint_eq_iff (g h : FundamentalGroup X x₀) :
    inverseOrbitFiberPoint x₀ φ e₀ g=inverseOrbitFiberPoint x₀ φ e₀ h ↔ φ g=φ h := by
  rw [Subtype.ext_iff]
  change (Quotient.mk'' (g⁻¹ • e₀) : MulAction.orbitRel.Quotient φ.ker (UniversalCover x₀)) =
    Quotient.mk'' (h⁻¹ • e₀) ↔ _
  rw [TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem,
    inv_inv,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]

theorem inverseOrbitFiberPoint_surjective : Surjective (inverseOrbitFiberPoint x₀ φ e₀) := by
  rintro ⟨b,hb⟩
  induction b using Quotient.inductionOn' with
  | h e =>
    change e.proj=e₀.proj at hb
    obtain ⟨g,hg⟩ := proj_eq_iff_mem_orbit.mp hb
    refine ⟨g⁻¹,?_⟩
    apply Subtype.ext
    change (Quotient.mk'' ((g⁻¹)⁻¹ • e₀) : MulAction.orbitRel.Quotient φ.ker (UniversalCover x₀)) =
      Quotient.mk'' e
    rw [inv_inv]
    exact congrArg (fun v : UniversalCover x₀ =>
      (Quotient.mk'' v : MulAction.orbitRel.Quotient φ.ker (UniversalCover x₀))) hg

def codeToFiber (hφ : Surjective φ) (c : C) : SubgroupProjectionFiber x₀ φ e₀ :=
  inverseOrbitFiberPoint x₀ φ e₀ (Classical.choose (hφ c))

theorem codeToFiber_of_image (hφ : Surjective φ) (g : FundamentalGroup X x₀) :
    codeToFiber x₀ φ e₀ hφ (φ g)=inverseOrbitFiberPoint x₀ φ e₀ g := by
  apply (inverseOrbitFiberPoint_eq_iff x₀ φ e₀ _ _).mpr
  exact Classical.choose_spec (hφ (φ g))

theorem codeToFiber_bijective (hφ : Surjective φ) : Bijective (codeToFiber x₀ φ e₀ hφ) := by
  constructor
  · intro a b hab
    have h := (inverseOrbitFiberPoint_eq_iff x₀ φ e₀ _ _).mp hab
    exact (Classical.choose_spec (hφ a)).symm.trans (h.trans (Classical.choose_spec (hφ b)))
  · intro b
    obtain ⟨g,hg⟩ := inverseOrbitFiberPoint_surjective x₀ φ e₀ b
    exact ⟨φ g,(codeToFiber_of_image x₀ φ e₀ hφ g).trans hg⟩

def subgroupProjectionFiberEquiv (hφ : Surjective φ) : C ≃ SubgroupProjectionFiber x₀ φ e₀ :=
  Equiv.ofBijective (codeToFiber x₀ φ e₀ hφ) (codeToFiber_bijective x₀ φ e₀ hφ)

theorem subgroupProjectionFiberEquiv_inverseOrbit (hφ : Surjective φ)
    (g : FundamentalGroup X x₀) :
    subgroupProjectionFiberEquiv x₀ φ e₀ hφ (φ g)=inverseOrbitFiberPoint x₀ φ e₀ g :=
  codeToFiber_of_image x₀ φ e₀ hφ g

theorem subgroupProjectionFiberEquiv_coordinate (hφ : Surjective φ)
    (g : FundamentalGroup X x₀) :
    (subgroupProjectionFiberEquiv x₀ φ e₀ hφ).symm (inverseOrbitFiberPoint x₀ φ e₀ g)=φ g := by
  rw [←subgroupProjectionFiberEquiv_inverseOrbit x₀ φ e₀ hφ g]
  exact Equiv.symm_apply_apply _ _

#print axioms inverseOrbitFiberPoint_eq_iff
#print axioms inverseOrbitFiberPoint_surjective
#print axioms subgroupProjectionFiberEquiv
#print axioms subgroupProjectionFiberEquiv_coordinate
end KnotHolonomy.ContractRevision20261109.SourceSubgroupFiberCoordinates
