import CT05ActualOpenRelativeSmall
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05ActualSmallCochainInverse
open CT05ActualOpenRelativeSmall

private abbrev Chain := ChainComplex (ModuleCat.{0} ℤ) ℕ
private abbrev Cochain := CochainComplex (ModuleCat.{0} ℤ) ℕ
private abbrev Dual : (ModuleCat.{0} ℤ)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  (linearYoneda ℤ (ModuleCat.{0} ℤ)).obj Z

/-- Contravariant cochains are the actual linear functionals on the
degreewise integral singular chains, including the literal transposed d. -/
def IntegralCochainsOf : Chainᵒᵖ ⥤ Cochain :=
  (HomologicalComplex.opFunctor (ModuleCat ℤ) (ComplexShape.down ℕ)) ⋙
    Dual.mapHomologicalComplex (ComplexShape.up ℕ)

private def transposeHomotopy {A B : Chain} {f g : A ⟶ B}
    (h : Homotopy f g) :
    Homotopy (IntegralCochainsOf.map f.op) (IntegralCochainsOf.map g.op) :=
  Dual.mapHomotopy h.op

/-- We transpose both of the supplied actual homotopy equations.
This uses additivity and does not apply Hom to a quasi-isomorphism. -/
def integralCochainDualHomotopyEquiv {A B : Chain} (e : HomotopyEquiv A B) :
    HomotopyEquiv (IntegralCochainsOf.obj (op B)) (IntegralCochainsOf.obj (op A)) := by
  refine ⟨IntegralCochainsOf.map e.hom.op,IntegralCochainsOf.map e.inv.op,?_,?_⟩
  · have h := transposeHomotopy e.homotopyInvHomId
    have hi : IntegralCochainsOf.map (𝟙 B).op = 𝟙 (IntegralCochainsOf.obj (op B)) :=
      IntegralCochainsOf.map_id (op B)
    rw [op_comp,IntegralCochainsOf.map_comp,hi] at h
    exact h
  · have h := transposeHomotopy e.homotopyHomInvId
    have hi : IntegralCochainsOf.map (𝟙 A).op = 𝟙 (IntegralCochainsOf.obj (op A)) :=
      IntegralCochainsOf.map_id (op A)
    rw [op_comp,IntegralCochainsOf.map_comp,hi] at h
    exact h

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing
open GP031045V2 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- A concrete cochain homotopy inverse for the actual CT01 open-cover
small-chain restriction, on native integral coefficient modules. -/
def actualCT05SmallCochainHomotopyEquiv (K : CT01Data x d G) :=
  integralCochainDualHomotopyEquiv (actualCT05SmallChainHomotopyEquiv x d G K)

theorem actualCT05SmallCochain_literal_restriction (K : CT01Data x d G) :
    (actualCT05SmallCochainHomotopyEquiv x d G K).hom =
      IntegralCochainsOf.map
        (SSet.chainComplexMap ((TopCat.of (ActualTwoCapAttachment x d G)).smallSingularSubcomplex
          (actualCT05Cover x d G)).ι Z).op := by
  change IntegralCochainsOf.map (actualCT05SmallChainHomotopyEquiv x d G K).hom.op = _
  rw [actualCT05SmallChainHomotopyEquiv_literal_hom]

#print axioms integralCochainDualHomotopyEquiv
#print axioms actualCT05SmallCochain_literal_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05ActualSmallCochainInverse
