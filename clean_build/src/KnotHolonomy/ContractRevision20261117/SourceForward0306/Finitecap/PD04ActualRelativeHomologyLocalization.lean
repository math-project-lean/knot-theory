import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04HomologyClearsDenominators
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RelativeCoefficientTorsion
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
theorem actual_relative_integer_to_rational (A : Set X) (n : ℕ) :
    Clears (integerToRationalRelativeH A n) ∧ TorsionKernel (integerToRationalRelativeH A n) := by
  let Q := (qSubsetPair A).chainComplex coeff
  let f := rationalizeRelative A
  have den (j : ℕ) : Clears (f.f j) := by
    intro y
    obtain ⟨m,hm,b,hb⟩ := relative_chain_denominator A j y
    refine ⟨m,hm,b,?_⟩
    change m • y = ((rationalizeRelative A).f j).hom b
    exact (Nat.cast_smul_eq_nsmul ℚ m (show ((qSubsetPair A).chainComplex coeff).X j from y)).symm.trans hb
  have tors (j : ℕ) : TorsionKernel (f.f j) := relative_coefficient_kernel_torsion A j
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map f
  have d : Clears (HomologicalComplex.homologyMap f n) := clears_homology φ (den _) (tors _)
  have k : TorsionKernel (HomologicalComplex.homologyMap f n) := torsion_kernel_homology φ (den _) (tors _)
  let e := (asIntegerHomologyNat n).app Q
  constructor
  · intro y
    obtain ⟨m,hm,b,hb⟩ := d (e.inv.hom y)
    refine ⟨m,hm,b,?_⟩
    have q := congrArg e.hom.hom hb
    rw [map_nsmul,show e.hom.hom (e.inv.hom y) = y from ConcreteCategory.congr_hom e.inv_hom_id y] at q
    exact q
  · intro b hb
    apply k b
    apply e.toLinearEquiv.injective
    exact hb.trans (map_zero _).symm
#print axioms actual_relative_integer_to_rational
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
