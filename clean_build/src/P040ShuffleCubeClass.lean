import P040ProductCubeCoordinateEvaluation
import P040ProductCubeHomologyEvaluation

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap PD04 P040DG03 P040DG05 P040DG06 P040DG11 PD03Reentry1024

theorem modelFullEvaluation_small_lift (z : modelSmallChain.cycles 8)
    (c : (awQChains (TopCat.of (V 8))).X 8)
    (lift : (modelSmallChain.iCycles 8).hom z = ((modelSmallPair.chainComplexπ coeff).f 8).hom c) :
    modelFullEvaluation ((HomologicalComplex.homologyMap modelComparisonChain 8).hom
      ((modelSmallChain.homologyπ 8).hom z)) = joinedCupScalar44 modelA modelA c := by
  rw [modelFullEvaluation_small_readback,lift]
  have h := ConcreteCategory.congr_hom
    (unionCap_readback (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 4 normalModelCochain) c
  change (unionCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 4 normalModelCochain).hom
      (((modelSmallPair.chainComplexπ coeff).f 8).hom c) =
    (outputCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual 4 4 normalModelCochain).hom c at h
  rw [h]
  unfold outputCap
  rw [PD01Data.actual.cap_eq]
  change (modelA.hom (((pairChainMap baseModelProjection).f 4).hom
    ((pairπ baseModelPair 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4
        (pairπ P040DG06.normalFirstModelPair 4 ≫ normalModelCochain)).hom c)))).down = _
  rw [normalModelCochain_readback]
  have hn := ConcreteCategory.congr_hom (pairπ_natural_f baseModelProjection 4)
    ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 modelA)).hom c)
  change ((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom
    (((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 modelA)).hom c)) =
    ((pairChainMap baseModelProjection).f 4).hom ((pairπ baseModelPair 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 modelA)).hom c)) at hn
  rw [←hn]
  rfl

/-- Every genuine small-support cycle represented by the actual shuffle
of the two original mu4 chains is the fixed, positively calibrated mu8
in the original rational puncture group. -/
theorem joinedShuffleCube44_class_of_cycle (z : modelSmallChain.cycles 8)
    (literal : (modelSmallChain.iCycles 8).hom z =
      ((modelSmallPair.chainComplexπ coeff).f 8).hom joinedShuffleCube44) :
    (HomologicalComplex.homologyMap modelFullToPuncture8 8).hom
      ((HomologicalComplex.homologyMap modelComparisonChain 8).hom
        ((modelSmallChain.homologyπ 8).hom z)) = rationalLiteralEightClass := by
  apply rational_eight_evaluation_unique rationalEightEvaluation rationalEightEvaluation_positive
  rw [rationalEightEvaluation_full,modelFullEvaluation_small_lift z joinedShuffleCube44 literal]
  exact joinedShuffleCube44_value

#print axioms joinedShuffleCube44_class_of_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
