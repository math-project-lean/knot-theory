import P040SigmaLocalCapHomology
import P040SigmaNormalBoxHomotopy

/-! Literal representative and projection readbacks for the actual local
normal-first cube calculation used in global support naturality. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07 PD04 P040DG05 PD03Reentry1024

abbrev modelComparisonChain := SSetPair.chainComplexMap
  (publicUnionComparison (TopCat.of (V 4)) (offBlock false) (offBlock true)) coeff

def modelFullCube4 : modelFullChain.X 4 :=
  ((modelFullPair.chainComplexπ coeff).f 4).hom (cubeQ 4)

theorem modelComparison_cube_readback :
    (modelComparisonChain.f 4).hom modelSmallCube4 = modelFullCube4 := by
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 4)
    (publicUnionComparison_π (TopCat.of (V 4)) (offBlock false) (offBlock true))) (cubeQ 4)

theorem modelFullCube4_closed : (modelFullChain.d 4 3).hom modelFullCube4 = 0 := by
  rw [←modelComparison_cube_readback]
  have h := ConcreteCategory.congr_hom (modelComparisonChain.comm 4 3) modelSmallCube4
  change (modelFullChain.d 4 3).hom ((modelComparisonChain.f 4).hom modelSmallCube4) =
    (modelComparisonChain.f 3).hom ((modelSmallChain.d 4 3).hom modelSmallCube4) at h
  rw [modelSmallCube4_closed,map_zero] at h
  exact h

/-- The public class has the literal quotient of the original 4! cube
as its actual representative. -/
theorem modelPublicCubeClass4_readback :
    modelPublicCubeClass4 = (modelFullChain.homologyπ 4).hom
      (modelFullChain.moduleCatCyclesMk modelFullCube4 3 (by simp) modelFullCube4_closed) := by
  have h := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    modelComparisonChain modelSmallCube4 3 (by simp) modelSmallCube4_closed
  change modelPublicCubeClass4 = _ at h
  apply h.trans
  apply congrArg (modelFullChain.homologyπ 4).hom
  apply modelFullChain.moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact modelComparison_cube_readback

theorem model_offBlock_union : offBlock false ∪ offBlock true = ({(0:V 4)}ᶜ : Set (V 4)) := by
  rw [offBlock,offBlock,←Set.compl_inter,blockZero_inter]

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (V 2))
    {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def normalBoxBaseMap (p : Y) : C(V 2,Y) where
  toFun b := normalPoint Y e p (G.radius p) b
  continuous_toFun := (e p).symm.continuousOn.comp_continuous
    (normalCoordinate_continuous Y e p (G.radius p))
    (fun b => by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 b)

theorem normalBoxBaseMap_off_zero (p : Y) :
    MapsTo (normalBoxBaseMap Y e G p) ({(0:V 2)}ᶜ : Set (V 2)) ({p}ᶜ : Set Y) := by
  intro b hb hbp
  change normalPoint Y e p (G.radius p) b = p at hbp
  have hinside : normalCoordinate Y e p (G.radius p) b ∈ (e p).target := by
    simpa [normalCoordinate,boxBaseCoordinate] using G.base_inside p 1 b
  have h := (e p).right_inv hinside
  change e p (normalPoint Y e p (G.radius p) b) = e p p + G.radius p • clamped2 b at h
  rw [hbp] at h
  have hz : G.radius p • clamped2 b = 0 :=
    add_left_cancel (h.symm.trans (add_zero _).symm)
  exact hb ((clamped2_eq_zero_iff b).mp
    ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (G.radius_pos p))))

theorem normalBox_first_value (p : Y) (v : V 4) :
    (normalBoxMap Y e G p 1 v).val.1 = normalBoxBaseMap Y e G p (blockProj true v) := by
  change (e p).symm (boxBaseCoordinate Y e p (G.radius p) 1 (blockProj true v)) =
    normalPoint Y e p (G.radius p) (blockProj true v)
  simp [boxBaseCoordinate,normalPoint,normalCoordinate]

theorem normalBox_first_commutes (p : Y) :
    TopCat.ofHom (normalBoxMap Y e G p 1) ≫ tubeFirst T =
      TopCat.ofHom (blockProj true) ≫ TopCat.ofHom (normalBoxBaseMap Y e G p) := by
  ext v
  exact normalBox_first_value Y e G p v

theorem normalBox_base_off_point (p : Y) :
    MapsTo (normalBoxMap Y e G p 1) (offBlock true) (fun q : T => q.val.1 ≠ p) := by
  intro v hv
  change (normalBoxMap Y e G p 1 v).val.1 ≠ p
  rw [normalBox_first_value]
  exact normalBoxBaseMap_off_zero Y e G p hv

/-- The original tube-box pullback, with its proved same normal-fibre
class, has the literal +1 cap readback in rational relative homology. -/
theorem normalBox_public_cap22
    (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (V 2))
    {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)
    (ec : ∀ p, p ∈ (e p).source) (p : Y)
    (τ : (dualQ (normalTubePair Y T)).X 2)
    (hτ : ((dualQ (normalTubePair Y T)).d 2 3).hom τ = 0)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 2).hom
        (cohomologyClass2 (normalTubePair Y T) τ hτ) =
          planeNormalizedClass) :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((publicHomologyCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2
        ((pairChainMap (normalBoxPair Y e G p 1)).f 2 ≫ τ)
        (pullbackCochain2_closed _ τ hτ)
        (blockZero_closed false).isOpen_compl (blockZero_closed true).isOpen_compl 2).hom
        modelPublicCubeClass4) = modelTwoCubeClass := by
  obtain ⟨β,hβ⟩ := normalBox_rankTwo_gauge Y e G ec p τ hτ same
  exact model_public_cap22_gauge _ (pullbackCochain2_closed _ τ hτ) β hβ

#print axioms normalBox_public_cap22
#print axioms modelPublicCubeClass4_readback
#print axioms normalBox_first_commutes
#print axioms normalBox_base_off_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
