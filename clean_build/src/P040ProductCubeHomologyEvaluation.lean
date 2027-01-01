import P040RationalCubeCalibration
import P040DG11Kronecker

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap PD04 P040DG03 P040DG05 P040DG06 P040DG11 PD03Reentry1024

abbrev modelA : (punctureQ 4).X 4 ⟶ coeff := AD08.normalizedCochain AD08.retainedCocycle

def modelFourEvaluation : AD08.C.homology 4 →ₗ[ℚ] ℚ :=
  rationalCoefficientValue.comp (cocycleEvaluation 4 modelA AD08_model_closed).hom

theorem modelFourEvaluation_cube : modelFourEvaluation modelFourCubeClass = 1 := by
  change ((cocycleEvaluation 4 modelA AD08_model_closed).hom modelFourCubeClass).down = 1
  unfold modelFourCubeClass
  rw [cocycleEvaluation_cycle]
  exact AD08_normal_coefficient_one

def modelFullEvaluation : modelFullChain.homology 8 →ₗ[ℚ] ℚ :=
  modelFourEvaluation.comp
    ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom.comp
      (publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom)

theorem modelFullEvaluation_cube : modelFullEvaluation modelPublicCubeClass8 = 1 := by
  change modelFourEvaluation ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom
      ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
        modelPublicCubeClass8)) = 1
  rw [normalized_model_public_cap44_homology,modelFourEvaluation_cube]

def punctureToModelFull8 : punctureQ 8 ⟶ modelFullChain :=
  eqToHom (congrArg (fun A : Set (V 8) => (qSubsetPair A).chainComplex coeff) model_offBlock_union.symm)

theorem modelFull_puncture_inverse : modelFullToPuncture8 ≫ punctureToModelFull8 = 𝟙 _ := by
  simp [modelFullToPuncture8,punctureToModelFull8]

def rationalEightEvaluation : (punctureQ 8).homology 8 →ₗ[ℚ] ℚ :=
  modelFullEvaluation.comp (HomologicalComplex.homologyMap punctureToModelFull8 8).hom

theorem rationalEightEvaluation_full (w : modelFullChain.homology 8) :
    rationalEightEvaluation ((HomologicalComplex.homologyMap modelFullToPuncture8 8).hom w) =
      modelFullEvaluation w := by
  change modelFullEvaluation ((HomologicalComplex.homologyMap punctureToModelFull8 8).hom
    ((HomologicalComplex.homologyMap modelFullToPuncture8 8).hom w)) = _
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.homologyMap f 8) modelFull_puncture_inverse) w
  simpa only [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_id,
    ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply] using congrArg modelFullEvaluation h

theorem rationalEightEvaluation_positive : rationalEightEvaluation rationalLiteralEightClass = 1 := by
  change rationalEightEvaluation ((integerToRationalRelativeH ({(0:V 8)}ᶜ) 8).hom literalEightClass) = 1
  rw [←literalEight_rational_model,rationalEightEvaluation_full,modelFullEvaluation_cube]

/-- The actual public evaluator is read on any representative in the
original small-support quotient by the original AW cap and base projection. -/
theorem modelFullEvaluation_small_readback (z : modelSmallChain.cycles 8) :
    modelFullEvaluation ((HomologicalComplex.homologyMap modelComparisonChain 8).hom
      ((modelSmallChain.homologyπ 8).hom z)) =
      (modelA.hom (((pairChainMap baseModelProjection).f 4).hom
        ((unionCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
          SC20.actual PD01Data.actual PD02Data.actual 4 4 normalModelCochain).hom
          ((modelSmallChain.iCycles 8).hom z)))).down := by
  have h := ConcreteCategory.congr_hom
    (publicHomologyCap_comparison (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
      (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4)
      ((modelSmallChain.homologyπ 8).hom z)
  change (publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
      (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
      ((HomologicalComplex.homologyMap modelComparisonChain 8).hom
        ((modelSmallChain.homologyπ 8).hom z)) =
    (smallHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed 4).hom
      ((modelSmallChain.homologyπ 8).hom z) at h
  dsimp only [modelFullEvaluation,LinearMap.comp_apply]
  change modelFourEvaluation ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom
      ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
        ((HomologicalComplex.homologyMap modelComparisonChain 8).hom
          ((modelSmallChain.homologyπ 8).hom z)))) = _
  rw [h,smallHomologyCap44_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  change ((cocycleEvaluation 4 modelA AD08_model_closed).hom _).down = _
  rw [cocycleEvaluation_cycle]

#print axioms rationalEightEvaluation_positive
#print axioms modelFullEvaluation_small_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
