import P040DG06HomologyCapReadback

/-! The literal local 4+4 cap calculation descends through the original
small/full support comparison and is invariant under the actual AD08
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap DG07 PD04 P040DG03 P040DG05 PD03Reentry1024

abbrev modelFullPair := fullUnionPair (TopCat.of (V 8)) (offBlock false) (offBlock true)
abbrev modelFullChain := modelFullPair.chainComplex coeff

def modelSmallCubeClass8 : modelSmallChain.homology 8 :=
  (modelSmallChain.homologyπ 8).hom modelSmallCube8Cycle

def modelPublicCubeClass8 : modelFullChain.homology 8 :=
  (HomologicalComplex.homologyMap (SSetPair.chainComplexMap
    (publicUnionComparison (TopCat.of (V 8)) (offBlock false) (offBlock true)) coeff) 8).hom
      modelSmallCubeClass8

theorem modelFourCube_closed :
    (AD08.C.d 4 3).hom (((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom (cubeQ 4)) = 0 := by
  rw [←AD08_original_cube_literal]
  exact AD08.OriginalCube.boundary

def modelFourCubeClass : AD08.C.homology 4 :=
  (AD08.C.homologyπ 4).hom (AD08.C.moduleCatCyclesMk
    (((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom (cubeQ 4)) 3 (by simp) modelFourCube_closed)

theorem normalized_model_small_cap44_homology :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom
      ((smallHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed 4).hom
        modelSmallCubeClass8) = modelFourCubeClass := by
  unfold modelSmallCubeClass8
  rw [smallHomologyCap44_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  unfold modelFourCubeClass
  apply congrArg (AD08.C.homologyπ 4).hom
  apply AD08.C.moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
  simp only [modelSmallCube8Cycle,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact normalized_model_small_cap44

theorem normalized_model_public_cap44_homology :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom
      ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
        modelPublicCubeClass8) = modelFourCubeClass := by
  have h := ConcreteCategory.congr_hom
    (publicHomologyCap_comparison (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
      (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4)
      modelSmallCubeClass8
  change (publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 normalModelCochain normalModelCochain_closed
      (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
      modelPublicCubeClass8 = _ at h
  rw [h]
  exact normalized_model_small_cap44_homology

/-- The actual degree-three gauge does not change the public local cap. -/
theorem model_public_cap44_gauge
    (a : (relQ normalFirstModelPair).X 4 ⟶ coeff)
    (ha : (relQ normalFirstModelPair).d 5 4 ≫ a = 0)
    (β : (relQ normalFirstModelPair).X 3 ⟶ coeff)
    (gauge : a = normalModelCochain + (relQ normalFirstModelPair).d 4 3 ≫ β) :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom
      ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 a ha
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
        modelPublicCubeClass8) = modelFourCubeClass := by
  have he := publicHomologyCap_cochain_representatives
    (TopCat.of (V 8)) (offBlock false) (offBlock true)
    SC20.actual PD01Data.actual PD02Data.actual
    (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl
    4 4 normalModelCochain a normalModelCochain_closed ha
    (show CochainEquivalent (relQ normalFirstModelPair) 4 normalModelCochain a from ⟨β,gauge⟩)
  rw [←he]
  exact normalized_model_public_cap44_homology

/-- The original tube-box pullback, with its proved same normal-fibre
class, has the literal +1 cap readback in rational relative homology. -/
theorem normalBox_public_cap44
    (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (V 4))
    {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)
    (ec : ∀ p, p ∈ (e p).source) (p : Y)
    (τ : (dualQ (normalTubePair Y T)).X 4)
    (hτ : ((dualQ (normalTubePair Y T)).d 4 5).hom τ = 0)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 4).hom
        (cohomologyClass4 (normalTubePair Y T) τ hτ) =
          AD08.normalizedClass AD08.retainedCocycle) :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom
      ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4
        ((pairChainMap (normalBoxPair Y e G p 1)).f 4 ≫ τ)
        (pullbackCochain4_closed _ τ hτ)
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
        modelPublicCubeClass8) = modelFourCubeClass := by
  obtain ⟨β,hβ⟩ := normalBox_AD08_gauge Y e G ec p τ hτ same
  exact model_public_cap44_gauge _ (pullbackCochain4_closed _ τ hτ) β hβ

#print axioms normalized_model_small_cap44_homology
#print axioms model_public_cap44_gauge
#print axioms normalBox_public_cap44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
