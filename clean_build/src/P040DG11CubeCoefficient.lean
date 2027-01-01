import P040DG06LocalCubeClasses

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap PD04 P040DG05 P040DG06
variable {X : Type} [TopologicalSpace X]

/-- The categorical cycle of the existing literal kernel element. -/
def literalCategoricalCycle (A : Set X) (k : ℕ)
    (z : ((integralRelativeChains A).sc k).g.hom.ker) : (integralRelativeChains A).cycles k :=
  (integralRelativeChains A).moduleCatCyclesMk z.val ((ComplexShape.down ℕ).next k) rfl z.property

def rationalizedLiteralCycle (A : Set X) (k : ℕ)
    (z : ((integralRelativeChains A).sc k).g.hom.ker) :
    ((qSubsetPair A).chainComplex coeff).cycles k :=
  PD06.rationalCycleFromIntegral (rationalizeRelative A) k (literalCategoricalCycle A k z)

/-- Exact coefficient change on the stored literal cycle representative. -/
theorem integerToRational_cycle_class (A : Set X) (k : ℕ)
    (z : ((integralRelativeChains A).sc k).g.hom.ker) :
    (integerToRationalRelativeH A k).hom (moduleHomologyClass ((integralRelativeChains A).sc k) z) =
      (((qSubsetPair A).chainComplex coeff).homologyπ k).hom (rationalizedLiteralCycle A k z) :=
  (PD06.rationalCycleFromIntegral_π (rationalizeRelative A) k (literalCategoricalCycle A k z)).symm

theorem rationalizedLiteralCycle_chain (A : Set X) (k : ℕ)
    (z : ((integralRelativeChains A).sc k).g.hom.ker)
    (c : (integralSingularChains X).X k)
    (literal : z.val = ((integralRelativeChainSequence A).g.f k).hom c) :
    (((qSubsetPair A).chainComplex coeff).iCycles k).hom (rationalizedLiteralCycle A k z) =
      ((qSubsetπ A).f k).hom (fromIntegerBasis k c) := by
  rw [rationalizedLiteralCycle,PD06.rationalCycleFromIntegral_i,literalCategoricalCycle,
    HomologicalComplex.iCycles_moduleCatCyclesMk,literal]
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f k) (rationalizeRelative_proj A)) c

/-- The fixed PD04 integral mu4 maps to the exact AD08/DG06 quotient cube
class. This identifies the actual representatives, not merely rank one. -/
theorem literalFour_rational_model :
    (integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass = modelFourCubeClass := by
  rw [literalFourClass,integerToRational_cycle_class]
  apply congrArg (AD08.C.homologyπ 4).hom
  apply AD08.C.moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact rationalizedLiteralCycle_chain ({(0:V 4)}ᶜ) 4 literalFourCycle
    (cubeChain 4 fourOriginal) literalFourCycle_chain

/-- The actual public support union is exactly the puncture complement.
This is the canonical support equality map, with identity ambient chain. -/
def modelFullToPuncture8 : modelFullChain ⟶ punctureQ 8 :=
  eqToHom (congrArg (fun A : Set (V 8) => (qSubsetPair A).chainComplex coeff) model_offBlock_union)

theorem modelFullToPuncture8_π :
    modelFullPair.chainComplexπ coeff ≫ modelFullToPuncture8 =
      qSubsetπ ({(0:V 8)}ᶜ : Set (V 8)) := by
  have aux {A B : Set (V 8)} (h : A = B) :
      qSubsetπ A ≫ eqToHom (congrArg (fun U : Set (V 8) => (qSubsetPair U).chainComplex coeff) h) =
        qSubsetπ B := by subst B; simp
  exact aux model_offBlock_union

/-- The literal public 8! cube, after its actual full-support equality map,
is precisely the rational image of the fixed PD04 integral mu8. -/
theorem literalEight_rational_model :
    (HomologicalComplex.homologyMap modelFullToPuncture8 8).hom modelPublicCubeClass8 =
      (integerToRationalRelativeH ({(0:V 8)}ᶜ) 8).hom literalEightClass := by
  rw [modelPublicCubeClass8_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  rw [literalEightClass,integerToRational_cycle_class]
  apply congrArg ((punctureQ 8).homologyπ 8).hom
  apply (punctureQ 8).moduleCat_iCycles_injective 8
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.f 8) modelFullToPuncture8_π) (cubeQ 8)
  exact h.trans (rationalizedLiteralCycle_chain ({(0:V 8)}ᶜ) 8 literalEightCycle
    (cubeChain 8 eightOriginal) literalEightCycle_chain).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
