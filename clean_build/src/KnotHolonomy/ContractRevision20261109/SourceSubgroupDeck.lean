import KnotHolonomy.ContractRevision20261109.SourceSubgroupFiberCoordinates

/-!
Homeomorphisms of the actual based-path subgroup cover, induced by the
fundamental-group action, together with their exact action on the literal
fibres. With the path coordinate phi(g), the action by a changes that
coordinate to phi(g)*phi(a)^{-1}. The inverse is forced by the original
universal-cover convention; it is not a change of meridian orientation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceSubgroupDeck
open TauCeti TauCeti.UniversalCover SourceSubgroupFiberCoordinates
variable {X C : Type*} [TopologicalSpace X] [Group C] (x₀ : X)
variable (φ : FundamentalGroup X x₀ →* C)

def quotientAction (g : FundamentalGroup X x₀) (b : SubgroupQuotient x₀ φ.ker) :
    SubgroupQuotient x₀ φ.ker :=
  (QuotientGroup.mk (s := φ.ker) g) • b

theorem quotientAction_mk (g : FundamentalGroup X x₀) (e : UniversalCover x₀) :
    quotientAction x₀ φ g (subgroupQuotientMap x₀ φ.ker e)=
      subgroupQuotientMap x₀ φ.ker (g • e) := rfl

theorem quotientAction_projection (g : FundamentalGroup X x₀) (b : SubgroupQuotient x₀ φ.ker) :
    subgroupQuotientProj x₀ φ.ker (quotientAction x₀ φ g b)=subgroupQuotientProj x₀ φ.ker b := by
  induction b using Quotient.inductionOn' with
  | h e => rfl

theorem quotientAction_continuous (g : FundamentalGroup X x₀) :
    Continuous (quotientAction x₀ φ g) := by
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  change Continuous (fun e : UniversalCover x₀ =>
    (Quotient.mk'' (g • e) : MulAction.orbitRel.Quotient φ.ker (UniversalCover x₀)))
  exact continuous_quotient_mk'.comp (continuous_const_smul g)

def quotientDeckHomeomorph (g : FundamentalGroup X x₀) :
    SubgroupQuotient x₀ φ.ker ≃ₜ SubgroupQuotient x₀ φ.ker where
  toFun := quotientAction x₀ φ g
  invFun := quotientAction x₀ φ g⁻¹
  left_inv b := by
    change ((g⁻¹ : FundamentalGroup X x₀) : FundamentalGroup X x₀ ⧸ φ.ker) •
      ((g : FundamentalGroup X x₀ ⧸ φ.ker) • b)=b
    simp
  right_inv b := by
    change (g : FundamentalGroup X x₀ ⧸ φ.ker) •
      (((g⁻¹ : FundamentalGroup X x₀) : FundamentalGroup X x₀ ⧸ φ.ker) • b)=b
    simp
  continuous_toFun := quotientAction_continuous x₀ φ g
  continuous_invFun := quotientAction_continuous x₀ φ g⁻¹

variable (e₀ : UniversalCover x₀)

def quotientFiberAction (g : FundamentalGroup X x₀) (b : SubgroupProjectionFiber x₀ φ e₀) :
    SubgroupProjectionFiber x₀ φ e₀ :=
  ⟨quotientAction x₀ φ g b.val,(quotientAction_projection x₀ φ g b.val).trans b.property⟩

theorem quotientFiberAction_inverseOrbit (g h : FundamentalGroup X x₀) :
    quotientFiberAction x₀ φ e₀ g (inverseOrbitFiberPoint x₀ φ e₀ h)=
      inverseOrbitFiberPoint x₀ φ e₀ (h*g⁻¹) := by
  apply Subtype.ext
  change (Quotient.mk'' (g • (h⁻¹ • e₀)) : MulAction.orbitRel.Quotient φ.ker (UniversalCover x₀))=
    Quotient.mk'' ((h*g⁻¹)⁻¹ • e₀)
  rw [mul_inv_rev,inv_inv,mul_smul]

theorem subgroupProjectionFiberEquiv_action (hφ : Surjective φ)
    (g : FundamentalGroup X x₀) (b : SubgroupProjectionFiber x₀ φ e₀) :
    (subgroupProjectionFiberEquiv x₀ φ e₀ hφ).symm (quotientFiberAction x₀ φ e₀ g b)=
      (subgroupProjectionFiberEquiv x₀ φ e₀ hφ).symm b*(φ g)⁻¹ := by
  obtain ⟨h,rfl⟩ := inverseOrbitFiberPoint_surjective x₀ φ e₀ b
  rw [quotientFiberAction_inverseOrbit,subgroupProjectionFiberEquiv_coordinate,
    subgroupProjectionFiberEquiv_coordinate,map_mul,map_inv]

#print axioms quotientDeckHomeomorph
#print axioms quotientAction_projection
#print axioms subgroupProjectionFiberEquiv_action
end KnotHolonomy.ContractRevision20261109.SourceSubgroupDeck
