import CT03RationalCoefficientBasis

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalCoefficient
open CT01LiteralIntegralRationalAbsolute CT01LiteralRationalLocalization

/-- The same rational singular homology used by the original Euler rank
and by the literal CT01 Mayer-Vietoris maps. -/
abbrev QHomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of X)).homology
    KnotHolonomy.Geometry.SurfaceHomology.rationalCoefficient n

/-- The kernel of the original integral-to-rational absolute homology map
is torsion. This applies the fixed native short-complex theorem to the
same coefficient chain map and its already verified injective degrees. -/
theorem absolute_torsion_kernel (X : Type) [TopologicalSpace X] (n : ℕ) :
    TorsionKernel (integerToRationalAbsoluteH X n) := by
  let Q := awQChains (TopCat.of X)
  let f := basisCoefficientChain X
  have den : ∀ j, Clears (f.f j) := by
    intro j y
    obtain ⟨m, hm, b, hb⟩ := absolute_chain_denominator j y
    refine ⟨m, hm, b, ?_⟩
    exact (Nat.cast_smul_eq_nsmul ℚ m
      (show (awQChains (TopCat.of X)).X j from y)).symm.trans hb
  have tors : ∀ j, TorsionKernel (f.f j) := by
    intro j y hy
    have h : fromIntegerBasis j y = fromIntegerBasis j 0 := hy.trans (map_zero (fromIntegerBasis j)).symm
    refine ⟨1, by decide, ?_⟩
    rw [integer_coefficient_injective j h, one_smul]
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) n).map f
  have ht := torsion_kernel_homology φ
    (den ((ComplexShape.down ℕ).prev n)) (tors n)
  let e := (asIntegerHomologyNat n).app Q
  intro x hx
  have hx0 : (HomologicalComplex.homologyMap f n).hom x = 0 := by
    exact e.toLinearEquiv.map_eq_zero_iff.mp hx
  exact ht x hx0

/-- Literal original coefficient map, with the unique integer module
structure written explicitly so ModuleCat and canonical integer actions
agree. Its values are definitionally the original coefficient map values. -/
def actualCoefficientMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    integralSingularHomology n X →ₗ[ℤ] QHomology X n where
  toFun := (integerToRationalAbsoluteH X n).hom
  map_add' := (integerToRationalAbsoluteH X n).hom.map_add
  map_smul' z h := map_intCast_smul (integerToRationalAbsoluteH X n).hom ℤ ℤ z h

theorem actualCoefficientMap_readback (X : Type) [TopologicalSpace X] (n : ℕ)
    (h : integralSingularHomology n X) :
    actualCoefficientMap X n h = (integerToRationalAbsoluteH X n).hom h := rfl

def actualRationalBasis {ι : Type*} (X : Type) [TopologicalSpace X] (n : ℕ)
    (b : Module.Basis ι ℤ (integralSingularHomology n X)) :
    Module.Basis ι ℚ (QHomology X n) :=
  localizedBasis b (actualCoefficientMap X n)
    (absolute_homology_clears_denominators n) (absolute_torsion_kernel X n)

theorem actualRationalBasis_apply {ι : Type*} (X : Type) [TopologicalSpace X] (n : ℕ)
    (b : Module.Basis ι ℤ (integralSingularHomology n X)) (i : ι) :
    actualRationalBasis X n b i = (integerToRationalAbsoluteH X n).hom (b i) :=
  localizedBasis_apply b (actualCoefficientMap X n)
    (absolute_homology_clears_denominators n) (absolute_torsion_kernel X n) i

theorem actualRationalBasis_finrank {ι : Type*} [Fintype ι]
    (X : Type) [TopologicalSpace X] (n : ℕ)
    (b : Module.Basis ι ℤ (integralSingularHomology n X)) :
    Module.finrank ℚ (QHomology X n) = Fintype.card ι :=
  Module.finrank_eq_card_basis (actualRationalBasis X n b)

theorem actualRationalBasis_finite {ι : Type*} [Finite ι]
    (X : Type) [TopologicalSpace X] (n : ℕ)
    (b : Module.Basis ι ℤ (integralSingularHomology n X)) :
    Module.Finite ℚ (QHomology X n) :=
  Module.Finite.of_basis (actualRationalBasis X n b)

/-- Actual rational/integral rank equality, applicable to both original W
and original X in every degree, with torsion permitted integrally. -/
theorem actual_finrank_eq (X : Type) [TopologicalSpace X] (n : ℕ) :
    Module.finrank ℚ (QHomology X n) =
      Module.finrank ℤ (integralSingularHomology n X) :=
  localized_finrank_eq (actualCoefficientMap X n)
    (absolute_homology_clears_denominators n) (absolute_torsion_kernel X n)

theorem actualRational_subsingleton (X : Type) [TopologicalSpace X] (n : ℕ)
    [Subsingleton (integralSingularHomology n X)] :
    Subsingleton (QHomology X n) :=
  subsingletonOfClearing (actualCoefficientMap X n)
    (absolute_homology_clears_denominators n)

#print axioms absolute_torsion_kernel
#print axioms actualRationalBasis
#print axioms actual_finrank_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalCoefficient
