import P040ReuseSphere754OriginalGenerator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

theorem nativePairChainIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeChainMap f hf ≫ (nativePairChainIso B).hom =
      (nativePairChainIso A).hom ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) integerCoefficient := by
  let := (integralRelativeChainSequence_shortExact A).epi_g
  apply (cancel_epi (integralRelativeChainSequence A).g).mp
  have hn : (integralRelativeChainSequence A).g ≫ integralRelativeChainMap f hf =
      integralSingularChainMap f ≫ (integralRelativeChainSequence B).g := by
    simp [integralRelativeChainMap,integralRelativeChainSequence,cokernel.map]
  rw [←Category.assoc,hn,Category.assoc,nativePairChainIso_quotient,
    ←Category.assoc,nativePairChainIso_quotient]
  exact TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap (TopCat.ofHom f) hf)
    integerCoefficient

/-- Canonical homology readback of the ACTUAL native relative map. -/
theorem nativePairHomologyIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (n : ℕ) :
    HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n ≫
      (nativePairHomologyIso B n).hom =
    (nativePairHomologyIso A n).hom ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) integerCoefficient n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
    nativePairChainIso_naturality]
/-- Exact original open-cover excision constructor readback. The order is
A (local deleted-pole complement), B (north membrane carrier). -/
theorem nativeOpenExcision_readback {X : Type} [TopologicalSpace X]
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (integralRelativeOpenExcisionIso n A B hA hB hcover).hom ≫ (nativePairHomologyIso A n).hom =
      (nativePairHomologyIso (subspaceIntersection A B) n).hom ≫
        TopPair.singularHomologyMap (TopPair.excisionMap (X:=TopCat.of X) B A) integerCoefficient n := by
  exact nativePairHomologyIso_naturality (singularSubspaceInclusion B) (fun _ hx => hx) n

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
