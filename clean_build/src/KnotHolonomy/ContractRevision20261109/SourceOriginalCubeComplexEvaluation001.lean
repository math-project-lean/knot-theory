import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRelativeEvaluation001
import KnotHolonomy.ContractRevision20261109.SourceComplexLocalToTorusIso001

/-! Transport the literal original cube evaluation to the actual ordered
C² coordinate cover and its actual radial torus map. This retains the
square-product cycle; comparison with the fixed clock torus is separate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeComplexEvaluation001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceCapSmallConePair SourceOriginalCubeFourClass001
open SourceOriginalCubePunctureChains001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeRelativeEvaluation001 SourceRationalMayerVietorisThree001
open SourceComplexProductCover001 SourcePinchedMayerNaturality001

def originalPunctureToComplex : C(OriginalPuncture,ComplexProductPuncture) where
  toFun v:=⟨complexStandardCoordinates.symm v.val,
    complexStandardInverse_puncture v.property⟩
  continuous_toFun:=(complexStandardCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem originalPunctureToComplex_left :
    MapsTo originalPunctureToComplex U complexLeftOpen := by
  rintro z ⟨i,hi,hz⟩ he
  have hr:=congrArg Complex.re he
  have him:=congrArg Complex.im he
  change z.val 0=0 at hr
  change z.val 1=0 at him
  fin_cases i <;> norm_num at hi
  · exact hz hr
  · exact hz him

theorem originalPunctureToComplex_right :
    MapsTo originalPunctureToComplex V complexRightOpen := by
  rintro z ⟨i,hi,hz⟩ he
  have hr:=congrArg Complex.re he
  have him:=congrArg Complex.im he
  change z.val 2=0 at hr
  change z.val 3=0 at him
  fin_cases i <;> norm_num at hi
  · exact hz hr
  · exact hz him

def originalOverlapToComplex : C(↥(U∩V),complexOverlapOpen) where
  toFun z:=⟨originalPunctureToComplex z.val,
    originalPunctureToComplex_left z.property.1,originalPunctureToComplex_right z.property.2⟩
  continuous_toFun:=(originalPunctureToComplex.continuous.comp continuous_subtype_val).subtype_mk _

def originalSquareProductTorusMap : C(↥(U∩V),Circle×Circle) :=
  complexOverlapTorus.comp originalOverlapToComplex

theorem originalCubeComplex_Mayer_naturality :
    boundaryThree originalPuncturedU_isOpen originalPuncturedV_isOpen originalPuncturedUV_cover ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalOverlapToComplex)) rationalCoefficient 2=
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalPunctureToComplex)) rationalCoefficient 3 ≫
      complexMayerBoundary rationalCoefficient :=
  TopCat.mayerVietorisδ_naturality rationalCoefficient
    originalPuncturedU_isOpen originalPuncturedV_isOpen originalPuncturedUV_cover
    complexLeftOpen_isOpen complexRightOpen_isOpen complexProduct_cover
    (TopCat.ofHom originalPunctureToComplex)
    originalPunctureToComplex_left originalPunctureToComplex_right 3 2 rfl

theorem originalComplexCubeFourClassQ_pair_boundary :
    coneProductPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
      originalComplexCubeFourClassQ=
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalPunctureToComplex)) rationalCoefficient 3
      (ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalAmbientCubeFourClassQ) := by
  have h:=TopPair.singularHomologyδ_naturality rationalCoefficient complexStandardPairIso.inv 4 3 rfl
  exact (congrArg (fun f=>f originalAmbientCubeFourClassQ) h).symm

theorem originalComplexCubeFourClassQ_Mayer :
    complexMayerBoundary rationalCoefficient
      (coneProductPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalComplexCubeFourClassQ)=
    -(SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalOverlapToComplex)) rationalCoefficient 2
      ((chainComplexQ ↥(U∩V)).homologyπ 2 (originalCubeUVPositiveCycleQ (ULift.up (1:ℚ))))) := by
  rw [originalComplexCubeFourClassQ_pair_boundary]
  have h:=congrArg (fun f=>f
    (ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
      originalAmbientCubeFourClassQ)) originalCubeComplex_Mayer_naturality
  change _ = complexMayerBoundary rationalCoefficient
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalPunctureToComplex)) rationalCoefficient 3
      (ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalAmbientCubeFourClassQ)) at h
  rw [←h]
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalOverlapToComplex)) rationalCoefficient 2
    (boundaryThree originalPuncturedU_isOpen originalPuncturedV_isOpen originalPuncturedUV_cover
      (ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalAmbientCubeFourClassQ))=_
  exact (congrArg (fun z:(chainComplexQ ↥(U∩V)).homology 2=>
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalOverlapToComplex)) rationalCoefficient 2 z)
    originalAmbientCubeFourClassQ_pair_Mayer).trans (map_neg _ _)

theorem originalComplexCubeFourClassQ_torus_value :
    complexRelativeToTorus rationalCoefficient originalComplexCubeFourClassQ=
    -(SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalSquareProductTorusMap)) rationalCoefficient 2
      ((chainComplexQ ↥(U∩V)).homologyπ 2 (originalCubeUVPositiveCycleQ (ULift.up (1:ℚ))))) := by
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom complexOverlapTorus)) rationalCoefficient 2
    (complexMayerBoundary rationalCoefficient
      (coneProductPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalComplexCubeFourClassQ))=_
  rw [originalComplexCubeFourClassQ_Mayer,map_neg]
  congr 1
  change (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalOverlapToComplex)) rationalCoefficient 2 ≫
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom complexOverlapTorus)) rationalCoefficient 2) _=_
  rw [←SSet.homologyMap_comp,←TopCat.toSSet.map_comp]
  rfl

#print axioms originalComplexCubeFourClassQ_torus_value
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeComplexEvaluation001
