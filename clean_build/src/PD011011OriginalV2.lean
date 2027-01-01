import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20
import SC20951AllFields
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD01Reentry1011
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
theorem original_coefficient (k : ℕ) : originalQChain (X:=X) k = fromIntegerBasis k :=
 SC20946.originalQChain_eq_actual_basis_map k

theorem cap_unique (Y : TopCat.{0}) (p q : ℕ) (A : (awQChains Y).X p ⟶ coeff)
 (F : (awQChains Y).X (p+q) ⟶ (awQChains Y).X q)
 (h : ∀ s : simplex Y (p+q), (TopCat.toSSet.obj Y).ιChainComplex s ≫ F =
   (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).1 ≫ A ≫
   (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).2) :
 F = rationalAWChains Y p q A := by
 apply (TopCat.toSSet.obj Y).chainComplex_hom_ext
 intro s
 exact (h s).trans (rationalAWChains_onSimplex Y p q A s).symm

theorem original_rational_cap (φ : Chain 2 X →+ ULift.{0} ℚ) (c : Chain 4 X) :
 (rationalAWChains (TopCat.of X) 2 2 (rationalCochainOnIntegral 2 φ)).hom (originalQChain 4 c) =
 ((integralSingularChainBasis 4 X).constr ℕ (fun σ =>
  (φ (integralSimplexChain 2 (faceTwoOfFour false σ))).down •
    originalQChain 2 (integralSimplexChain 2 (faceTwoOfFour true σ)))) c := by
 rw [original_coefficient]
 have h := original_rational_front_back φ c
 simpa only [original_coefficient] using h

theorem coefficient_readback (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) (c : Chain k X) :
 (rationalCochainOnIntegral k φ).hom (originalQChain k c) = φ c := by
 rw [original_coefficient]
 exact rationalCochainOnIntegral_readback k φ c
#print axioms original_rational_cap
#print axioms cap_unique
#print axioms coefficient_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD01Reentry1011
