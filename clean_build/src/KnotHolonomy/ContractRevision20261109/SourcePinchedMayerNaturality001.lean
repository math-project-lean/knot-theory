import KnotHolonomy.ContractRevision20261109.SourcePinchedGaussCoverMap001

/-! The actual relative-H4 / Mayer--Vietoris / original-Gauss square,
with the existing (+i_U,-i_V) connecting map throughout. The original
four cap normal maps satisfy this square. Evaluation on the original
oriented local class is a separate remaining obligation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourcePinchedMayerNaturality001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapSmallConePair SourceCapFiniteLocalNormal SourceCapRawChartPair
open SourceOrientedAffineSphereHomotopy SourcePinchedAffineDifference SourceCapPinchedGaussPair
open SourceComplexProductCover001 SourceAmbientFourCover001 SourceOriginalCircleTorus001
open SourcePinchedGaussCoverMap001

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

def complexMayerBoundary :
    (TopCat.toSSet.obj (TopCat.of ComplexProductPuncture)).homology R 3 ⟶
      (TopCat.toSSet.obj (TopCat.of complexOverlapOpen)).homology R 2 :=
  TopCat.mayerVietorisδ R (X:=TopCat.of ComplexProductPuncture)
    complexLeftOpen_isOpen complexRightOpen_isOpen complexProduct_cover 3 2 rfl

def ambientMayerBoundary :
    (TopCat.toSSet.obj (TopCat.of AmbientFourPuncture)).homology R 3 ⟶
      (TopCat.toSSet.obj (TopCat.of ambientEquatorOpen)).homology R 2 :=
  TopCat.mayerVietorisδ R (X:=TopCat.of AmbientFourPuncture)
    ambientPositiveOpen_isOpen ambientNegativeOpen_isOpen ambientFour_cover 3 2 rfl

def complexBoundaryToTorus :
    (TopCat.toSSet.obj (TopCat.of ComplexProductPuncture)).homology R 3 ⟶
      (TopCat.toSSet.obj (TopCat.of (Circle×Circle))).homology R 2 :=
  complexMayerBoundary R ≫
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom complexOverlapTorus)) R 2

def ambientBoundaryToSphere :
    (TopCat.toSSet.obj (TopCat.of AmbientFourPuncture)).homology R 3 ⟶
      (TopCat.toSSet.obj (TopCat.of Sphere2)).homology R 2 :=
  ambientMayerBoundary R ≫
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ambientEquatorProjection)) R 2

theorem pinchedOverlap_homology_commute (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom complexOverlapTorus)) R 2 ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (circleGaussMap A B h))) R 2 =
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (pinchedOverlapMap A B h))) R 2 ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ambientEquatorProjection)) R 2 := by
  rw [←SSet.homologyMap_comp,←TopCat.toSSet.map_comp,
    ←SSet.homologyMap_comp,←TopCat.toSSet.map_comp]
  have he:TopCat.ofHom complexOverlapTorus ≫ TopCat.ofHom (circleGaussMap A B h)=
      TopCat.ofHom (pinchedOverlapMap A B h) ≫ TopCat.ofHom ambientEquatorProjection := by
    change TopCat.ofHom ((circleGaussMap A B h).comp complexOverlapTorus)=
      TopCat.ofHom (ambientEquatorProjection.comp (pinchedOverlapMap A B h))
    rw [pinchedOverlap_original_Gauss]
  rw [he]

theorem pinchedMayer_gauss_naturality (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    complexBoundaryToTorus R ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (circleGaussMap A B h))) R 2 =
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (pinchedPunctureMap A B h))) R 3 ≫
      ambientBoundaryToSphere R := by
  have hn:=TopCat.mayerVietorisδ_naturality R
    complexLeftOpen_isOpen complexRightOpen_isOpen complexProduct_cover
    ambientPositiveOpen_isOpen ambientNegativeOpen_isOpen ambientFour_cover
    (TopCat.ofHom (pinchedPunctureMap A B h))
    (pinchedMapsToPositive A B h) (pinchedMapsToNegative A B h) 3 2 rfl
  change complexMayerBoundary R ≫
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (pinchedOverlapMap A B h))) R 2 =
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (pinchedPunctureMap A B h))) R 3 ≫
      ambientMayerBoundary R at hn
  dsimp only [complexBoundaryToTorus,ambientBoundaryToSphere]
  rw [Category.assoc,pinchedOverlap_homology_commute,←Category.assoc,hn,Category.assoc]

def complexRelativeToTorus : coneProductPuncturedPair.singularHomology R 4 ⟶
    (TopCat.toSSet.obj (TopCat.of (Circle×Circle))).homology R 2 :=
  coneProductPuncturedPair.singularHomologyδ R 4 3 rfl ≫ complexBoundaryToTorus R

def ambientRelativeToSphere : ambientFourPuncturedPair.singularHomology R 4 ⟶
    (TopCat.toSSet.obj (TopCat.of Sphere2)).homology R 2 :=
  ambientFourPuncturedPair.singularHomologyδ R 4 3 rfl ≫ ambientBoundaryToSphere R

theorem pinchedRelative_gauss_naturality (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    complexRelativeToTorus R ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (circleGaussMap A B h))) R 2 =
    TopPair.singularHomologyMap (pinchedAffinePair A B h) R 4 ≫ ambientRelativeToSphere R := by
  have hn:=TopPair.singularHomologyδ_naturality R (pinchedAffinePair A B h) 4 3 rfl
  change coneProductPuncturedPair.singularHomologyδ R 4 3 rfl ≫
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (pinchedPunctureMap A B h))) R 3 =
    TopPair.singularHomologyMap (pinchedAffinePair A B h) R 4 ≫
      ambientFourPuncturedPair.singularHomologyδ R 4 3 rfl at hn
  dsimp only [complexRelativeToTorus,ambientRelativeToSphere]
  rw [Category.assoc,pinchedMayer_gauss_naturality,←Category.assoc,hn,Category.assoc]

theorem capActual_relative_Gauss_naturality (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive other : Bool) :
    complexRelativeToTorus R ≫ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
      (circleGaussMap (capRawFirstCircle x d γ (!other)) (capRawSecondCircle x d η)
        (capRawCircles_disjoint x d γ η (!other))))) R 2 =
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4 ≫
      ambientRelativeToSphere R := by
  rw [capActualSmallDifference_homologyFour_pinched x d R γ η positive other]
  exact pinchedRelative_gauss_naturality R _ _ (capRawCircles_disjoint x d γ η (!other))

#print axioms pinchedRelative_gauss_naturality
#print axioms capActual_relative_Gauss_naturality
end KnotHolonomy.ContractRevision20261109.SourcePinchedMayerNaturality001
