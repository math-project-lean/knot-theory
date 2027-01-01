import CT06OriginalRawCapExtension
import CT01ActualIntegralWToClosedH2

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06ActualIsomorphisms

open DifferentialGeometry.Topology
open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06NativeCapHomology
open CT06OriginalCapNaturality CT05Packet CT01ActualIntegralWToClosedH2
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology

theorem module_bijective_of_inverse {A B : ModuleCat.{0} ℤ}
    (f : A ⟶ B) (g : B ⟶ A) (hfg : f ≫ g = 𝟙 A) (hgf : g ≫ f = 𝟙 B) :
    Function.Bijective f.hom := by
  have hf (a : A) : g.hom (f.hom a) = a := ConcreteCategory.congr_hom hfg a
  have hg (b : B) : f.hom (g.hom b) = b := ConcreteCategory.congr_hom hgf b
  refine ⟨?_,fun b => ⟨g.hom b,hg b⟩⟩
  intro a a' h
  exact (hf a).symm.trans ((congrArg g.hom h).trans (hf a'))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- Actual original inclusion, using the checked two-cap and S³⊔S³ MV proof. -/
theorem actual_CT06_literalPush_isIso : IsIso (literalPush ℤ x d S.completion) :=
  actual_CT01_original_W_to_X_integral_H2_iso x d S.completion
    (actual_CT01Data x d S.completion)

theorem actual_CT06_literalPush_bijective :
    Function.Bijective (literalPush ℤ x d S.completion).hom := by
  let := actual_CT06_literalPush_isIso x d n S
  exact module_bijective_of_inverse (literalPush ℤ x d S.completion)
    (inv (literalPush ℤ x d S.completion)) (IsIso.hom_inv_id _) (IsIso.inv_hom_id _)

/-- The inverse is exactly the r419-adopted CT05 restriction at the same clock. -/
theorem actual_CT06_extension_bijective :
    Function.Bijective (actual_CT05_Raw_CT06_extension x d n S).hom :=
  module_bijective_of_inverse (actual_CT05_Raw_CT06_extension x d n S)
    (actual_CT05_Raw_degree_two_restriction x d n S)
    (actual_CT05_Raw_CT06_extension_inverse x d n S).1
    (actual_CT05_Raw_CT06_extension_inverse x d n S).2

#print axioms actual_CT06_literalPush_isIso
#print axioms actual_CT06_literalPush_bijective
#print axioms actual_CT06_extension_bijective

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06ActualIsomorphisms
