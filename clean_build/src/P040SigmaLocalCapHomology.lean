import P040SigmaHomologyCapReadback

/-! The literal local 2+2 cap calculation descends through the original
small/full support comparison and is invariant under the actual rank-two
coboundary correction produced in a normal-first tube box. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap DG07 PD04 P040DG03 P040DG05 PD03Reentry1024

abbrev modelFullPair := fullUnionPair (TopCat.of (V 4)) (offBlock false) (offBlock true)
abbrev modelFullChain := modelFullPair.chainComplex coeff

def modelSmallCubeClass4 : modelSmallChain.homology 4 :=
  (modelSmallChain.homologyπ 4).hom modelSmallCube4Cycle

def modelPublicCubeClass4 : modelFullChain.homology 4 :=
  (HomologicalComplex.homologyMap (SSetPair.chainComplexMap
    (publicUnionComparison (TopCat.of (V 4)) (offBlock false) (offBlock true)) coeff) 4).hom
      modelSmallCubeClass4

theorem modelTwoCube_closed :
    ((punctureQ 2).d 2 1).hom
      (((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom (cubeQ 2)) = 0 := by
  have hc := graded22_output_closed modelSmallChain (relQ baseModelPair)
    (fun q => unionCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 q normalModelCochain)
    (fun q => unionCap_boundary (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 q normalModelCochain normalModelCochain_closed)
    modelSmallCube4Cycle
  simp only [modelSmallCube4Cycle,HomologicalComplex.iCycles_moduleCatCyclesMk] at hc
  rw [←normalized_model_small_cap22]
  have h := ConcreteCategory.congr_hom ((pairChainMap baseModelProjection).comm 2 1)
    ((unionCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain).hom modelSmallCube4)
  change ((punctureQ 2).d 2 1).hom (((pairChainMap baseModelProjection).f 2).hom _) =
    ((pairChainMap baseModelProjection).f 1).hom (((relQ baseModelPair).d 2 1).hom _) at h
  exact h.trans ((congrArg ((pairChainMap baseModelProjection).f 1).hom hc).trans (map_zero _))

def modelTwoCubeClass : (punctureQ 2).homology 2 :=
  ((punctureQ 2).homologyπ 2).hom ((punctureQ 2).moduleCatCyclesMk
    (((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom (cubeQ 2)) 1 (by simp) modelTwoCube_closed)

theorem normalized_model_small_cap22_homology :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((smallHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed 2).hom
        modelSmallCubeClass4) = modelTwoCubeClass := by
  unfold modelSmallCubeClass4
  rw [smallHomologyCap22_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  unfold modelTwoCubeClass
  apply congrArg ((punctureQ 2).homologyπ 2).hom
  apply (punctureQ 2).moduleCat_iCycles_injective 2
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
  simp only [modelSmallCube4Cycle,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact normalized_model_small_cap22

theorem normalized_model_public_cap22_homology :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
        (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
        modelPublicCubeClass4) = modelTwoCubeClass := by
  have h := ConcreteCategory.congr_hom
    (publicHomologyCap_comparison (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
      (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2)
      modelSmallCubeClass4
  change (publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 normalModelCochain normalModelCochain_closed
      (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
      modelPublicCubeClass4 = _ at h
  rw [h]
  exact normalized_model_small_cap22_homology

/-- The actual degree-one gauge does not change the public local cap. -/
theorem model_public_cap22_gauge
    (a : (relQ normalFirstModelPair).X 2 ⟶ coeff)
    (ha : (relQ normalFirstModelPair).d 3 2 ≫ a = 0)
    (β : (relQ normalFirstModelPair).X 1 ⟶ coeff)
    (gauge : a = normalModelCochain + (relQ normalFirstModelPair).d 2 1 ≫ β) :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 a ha
        (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
        modelPublicCubeClass4) = modelTwoCubeClass := by
  have he := publicHomologyCap_cochain_representatives
    (TopCat.of (V 4)) (offBlock false) (offBlock true)
    SC20.actual PD01Data.actual PD02Data.actual
    (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl
    2 2 normalModelCochain a normalModelCochain_closed ha
    (show CochainEquivalent (relQ normalFirstModelPair) 2 normalModelCochain a from ⟨β,gauge⟩)
  rw [←he]
  exact normalized_model_public_cap22_homology

#print axioms normalized_model_small_cap22_homology
#print axioms model_public_cap22_gauge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
