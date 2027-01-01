import P040DG11CoefficientSupportBase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralLiteralSmallComparison

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open PD04 DG01 DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The retained canonical cokernel comparison from native pairs to the
literal integral relative chains, at homology degree k. -/
def literalRelativeHIso (k : ℕ) (A : Set X) :
    (TopPair.ofSubset (X:=TopCat.of X) A).singularHomology (C:=ModuleCat ℤ) integralSingularCoefficients k ≅
      integralRelativeHomology k A :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) k).mapIso
    (fullPairToLiteral A)

def nativeIntegralRelativeChainMap (A : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f A B) :
    (qSubsetPair A).chainComplex CZ ⟶ (qSubsetPair B).chainComplex CZ :=
  TopPair.singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom f) h) CZ

/-- The canonical comparison commutes with each actual map of pairs. -/
theorem fullPairToLiteral_natural (A : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f A B) :
    nativeIntegralRelativeChainMap A B f h ≫ (fullPairToLiteral B).hom =
      (fullPairToLiteral A).hom ≫ integralRelativeChainMap f h := by
  have native : (qSubsetPair A).chainComplexπ CZ ≫ nativeIntegralRelativeChainMap A B f h =
      integralSingularChainMap f ≫ (qSubsetPair B).chainComplexπ CZ :=
    (SSetPair.chainComplexπ_naturality CZ
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap (TopCat.ofHom f) h))).symm
  have literal : (integralRelativeChainSequence A).g ≫ integralRelativeChainMap f h =
      integralSingularChainMap f ≫ (integralRelativeChainSequence B).g := by
    change cokernel.π _ ≫ cokernel.desc _ _ _ = _
    exact cokernel.π_desc _ _ _
  apply (cancel_epi ((qSubsetPair A).chainComplexπ CZ)).mp
  rw [←Category.assoc,native,Category.assoc,fullPairToLiteral_π,
    ←Category.assoc,fullPairToLiteral_π]
  exact literal.symm

/-- Actual native relative homology maps and the literal integral maps used
by the local-degree and original CT09 inputs commute under the same iso. -/
theorem literalRelativeHIso_natural (k : ℕ) (A : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f A B)
    (a : (TopPair.ofSubset (X:=TopCat.of X) A).singularHomology (C:=ModuleCat ℤ) integralSingularCoefficients k) :
    (literalRelativeHIso k B).hom.hom
      ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) h)
        integralSingularCoefficients k).hom a) =
      integralRelativeHomologyMap k f h ((literalRelativeHIso k A).hom.hom a) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) k
  have e := congrArg H.map (fullPairToLiteral_natural A B f h)
  rw [H.map_comp,H.map_comp] at e
  exact ConcreteCategory.congr_hom e a

/-- Restriction on a finite support is the original integral relative
restriction after canonical comparison, with no rationalization. -/
theorem literal_support_restriction (k : ℕ) {K L : Set X} (h : L ⊆ K)
    (a : Coefficient.supportH integralSingularCoefficients k K) :
    (literalRelativeHIso k Lᶜ).hom.hom
      (Coefficient.supportRestriction integralSingularCoefficients k h a) =
      integralRelativeHomologyMap k (ContinuousMap.id X) (compl_subset_compl.mpr h)
        ((literalRelativeHIso k Kᶜ).hom.hom a) :=
  literalRelativeHIso_natural k Kᶜ Lᶜ (ContinuousMap.id X) (compl_subset_compl.mpr h) a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
