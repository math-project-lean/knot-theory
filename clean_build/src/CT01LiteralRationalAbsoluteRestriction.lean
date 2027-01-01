import CT01LiteralIntegralRationalRelative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralIntegralRationalAbsolute

variable {X : Type} [TopologicalSpace X]

abbrev SupportH (n : ℕ) (K : Set X) :=
  ((qSubsetPair Kᶜ).chainComplex coeff).homology n

def absoluteRestriction (n : ℕ) (K : Set X) : AbsoluteH X n ⟶ SupportH n K :=
  HomologicalComplex.homologyMap (qSubsetπ Kᶜ) n

/-- The archived PD06 two-step projection (first empty denominator, then
restrict support) is exactly the literal quotient from the same absolute chains. -/
theorem absoluteRestriction_split (n : ℕ) (K : Set X) :
    absoluteRestriction n K =
      HomologicalComplex.homologyMap (qSubsetπ ((univ : Set X)ᶜ)) n ≫
        HomologicalComplex.homologyMap
          (qSubsetMap (ContinuousMap.id X) (compl_subset_compl.mpr (subset_univ K))) n := by
  let h : MapsTo (ContinuousMap.id X) ((univ : Set X)ᶜ) Kᶜ :=
    compl_subset_compl.mpr (subset_univ K)
  have eq := original_rational_π_nat (ContinuousMap.id X) h
  have hi : qPush (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ := by
    exact (QF.map_id (TopCat.toSSet.obj (TopCat.of X)))
  rw [hi,Category.id_comp] at eq
  change (rationalHomology n).map (qSubsetπ Kᶜ) =
    (rationalHomology n).map (qSubsetπ ((univ : Set X)ᶜ)) ≫
      (rationalHomology n).map (qSubsetMap (ContinuousMap.id X) h)
  rw [←Functor.map_comp,eq]

/-- Coefficient extension commutes with the genuine absolute-to-point (or
absolute-to-compact-support) projection, on the same topological space. -/
theorem integerToRationalAbsoluteH_restrict (n : ℕ) (K : Set X)
    (u : integralSingularHomology n X) :
    (absoluteRestriction n K).hom ((integerToRationalAbsoluteH X n).hom u) =
      (integerToRationalRelativeH Kᶜ n).hom (integralAbsoluteToRelative n Kᶜ u) := by
  let H := integerHomology n
  let C := awQChains (TopCat.of X)
  let D := (qSubsetPair Kᶜ).chainComplex coeff
  let w := qSubsetπ Kᶜ
  let z := asIntegerHomologyNat n
  have nat := z.hom.naturality w
  have comm : H.map ((integralRelativeChainSequence Kᶜ).g) ≫ H.map (rationalizeRelative Kᶜ) =
      H.map (basisCoefficientChain X) ≫ H.map (asIntegerComplex.map w) := by
    rw [←Functor.map_comp,←Functor.map_comp,rationalizeRelative_proj]
  have eq : (H.map (basisCoefficientChain X) ≫ (z.app C).hom) ≫
      asIntegerModule.map ((rationalHomology n).map w) =
      H.map ((integralRelativeChainSequence Kᶜ).g) ≫
        (H.map (rationalizeRelative Kᶜ) ≫ (z.app D).hom) := by
    rw [Category.assoc,←Category.assoc (H.map ((integralRelativeChainSequence Kᶜ).g)),comm,
      Category.assoc]
    exact congrArg (fun f => H.map (basisCoefficientChain X) ≫ f) nat.symm
  exact ConcreteCategory.congr_hom eq u

#print axioms absoluteRestriction_split
#print axioms integerToRationalAbsoluteH_restrict
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralIntegralRationalAbsolute
