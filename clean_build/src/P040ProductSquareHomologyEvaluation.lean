import P040SquareCubeCoefficient
import P040DG11Kronecker

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap PD04 P040DG03 P040DG05 P040SigmaModel P040DG11 PD03Reentry1024

abbrev modelA : (punctureQ 2).X 2 ⟶ coeff := planeRationalNormalized

def modelTwoEvaluation : (punctureQ 2).homology 2 →ₗ[ℚ] ℚ :=
  rationalCoefficientValue.comp (cocycleEvaluation 2 modelA planeRationalNormalized_closed).hom

theorem modelTwoEvaluation_cube : modelTwoEvaluation modelTwoCubeClass = 1 := by
  change ((cocycleEvaluation 2 modelA planeRationalNormalized_closed).hom modelTwoCubeClass).down = 1
  unfold modelTwoCubeClass
  erw [cocycleEvaluation_cycle]
  exact planeRationalNormalized_one

def modelFullEvaluation : modelFullChain.homology 4 →ₗ[ℚ] ℚ :=
  modelTwoEvaluation.comp
    ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom.comp
      (publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
        (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom)

theorem modelFullEvaluation_cube : modelFullEvaluation modelPublicCubeClass4 = 1 := by
  change modelTwoEvaluation ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
        (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
        modelPublicCubeClass4)) = 1
  rw [normalized_model_public_cap22_homology,modelTwoEvaluation_cube]

def punctureToModelFull4 : punctureQ 4 ⟶ modelFullChain :=
  eqToHom (congrArg (fun A : Set (V 4) => (qSubsetPair A).chainComplex coeff) model_offBlock_union.symm)

theorem modelFull_puncture_inverse : modelFullToPuncture4 ≫ punctureToModelFull4 = 𝟙 _ := by
  simp [modelFullToPuncture4,punctureToModelFull4]

def rationalFourEvaluation : (punctureQ 4).homology 4 →ₗ[ℚ] ℚ :=
  modelFullEvaluation.comp (HomologicalComplex.homologyMap punctureToModelFull4 4).hom

theorem rationalFourEvaluation_full (w : modelFullChain.homology 4) :
    rationalFourEvaluation ((HomologicalComplex.homologyMap modelFullToPuncture4 4).hom w) =
      modelFullEvaluation w := by
  change modelFullEvaluation ((HomologicalComplex.homologyMap punctureToModelFull4 4).hom
    ((HomologicalComplex.homologyMap modelFullToPuncture4 4).hom w)) = _
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.homologyMap f 4) modelFull_puncture_inverse) w
  simpa only [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_id,
    ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply] using congrArg modelFullEvaluation h

theorem rationalFourEvaluation_positive : rationalFourEvaluation P040ProductCube.rationalLiteralFourClass = 1 := by
  rw [←literalFour_rational_square,rationalFourEvaluation_full,modelFullEvaluation_cube]

/-- The actual public evaluator is read on any representative in the
original small-support quotient by the original AW cap and base projection. -/
theorem modelFullEvaluation_small_readback (z : modelSmallChain.cycles 4) :
    modelFullEvaluation ((HomologicalComplex.homologyMap modelComparisonChain 4).hom
      ((modelSmallChain.homologyπ 4).hom z)) =
      (modelA.hom (((pairChainMap baseModelProjection).f 2).hom
        ((unionCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
          SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain).hom
          ((modelSmallChain.iCycles 4).hom z)))).down := by
  have h := ConcreteCategory.congr_hom
    (publicHomologyCap_comparison (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
      (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2)
      ((modelSmallChain.homologyπ 4).hom z)
  change (publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
      (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
      ((HomologicalComplex.homologyMap modelComparisonChain 4).hom
        ((modelSmallChain.homologyπ 4).hom z)) =
    (smallHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed 2).hom
      ((modelSmallChain.homologyπ 4).hom z) at h
  dsimp only [modelFullEvaluation,LinearMap.comp_apply]
  change modelTwoEvaluation ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
        (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
        ((HomologicalComplex.homologyMap modelComparisonChain 4).hom
          ((modelSmallChain.homologyπ 4).hom z)))) = _
  rw [h,smallHomologyCap22_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  change ((cocycleEvaluation 2 modelA planeRationalNormalized_closed).hom _).down = _
  erw [cocycleEvaluation_cycle]

#print axioms rationalFourEvaluation_positive
#print axioms modelFullEvaluation_small_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
