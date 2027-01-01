import P040DG06LocalCapHomology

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap DG07 PD04 P040DG03 P040DG05 PD03Reentry1024

abbrev modelComparisonChain := SSetPair.chainComplexMap
  (publicUnionComparison (TopCat.of (V 8)) (offBlock false) (offBlock true)) coeff

def modelFullCube8 : modelFullChain.X 8 :=
  ((modelFullPair.chainComplexπ coeff).f 8).hom (cubeQ 8)

theorem modelComparison_cube_readback :
    (modelComparisonChain.f 8).hom modelSmallCube8 = modelFullCube8 := by
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 8)
    (publicUnionComparison_π (TopCat.of (V 8)) (offBlock false) (offBlock true))) (cubeQ 8)

theorem modelFullCube8_closed : (modelFullChain.d 8 7).hom modelFullCube8 = 0 := by
  rw [←modelComparison_cube_readback]
  have h := ConcreteCategory.congr_hom (modelComparisonChain.comm 8 7) modelSmallCube8
  change (modelFullChain.d 8 7).hom ((modelComparisonChain.f 8).hom modelSmallCube8) =
    (modelComparisonChain.f 7).hom ((modelSmallChain.d 8 7).hom modelSmallCube8) at h
  rw [modelSmallCube8_closed,map_zero] at h
  exact h

/-- The public class has the literal quotient of the original 8! cube
as its actual representative. -/
theorem modelPublicCubeClass8_readback :
    modelPublicCubeClass8 = (modelFullChain.homologyπ 8).hom
      (modelFullChain.moduleCatCyclesMk modelFullCube8 7 (by simp) modelFullCube8_closed) := by
  have h := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    modelComparisonChain modelSmallCube8 7 (by simp) modelSmallCube8_closed
  change modelPublicCubeClass8 = _ at h
  apply h.trans
  apply congrArg (modelFullChain.homologyπ 8).hom
  apply modelFullChain.moduleCat_iCycles_injective 8
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact modelComparison_cube_readback

theorem model_offBlock_union : offBlock false ∪ offBlock true = ({(0:V 8)}ᶜ : Set (V 8)) := by
  rw [offBlock,offBlock,←Set.compl_inter,blockZero44_inter]

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (V 4))
    {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def normalBoxBaseMap (p : Y) : C(V 4,Y) where
  toFun b := normalPoint Y e p (G.radius p) b
  continuous_toFun := (e p).symm.continuousOn.comp_continuous
    (normalCoordinate_continuous Y e p (G.radius p))
    (fun b => by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 b)

theorem normalBoxBaseMap_off_zero (p : Y) :
    MapsTo (normalBoxBaseMap Y e G p) ({(0:V 4)}ᶜ : Set (V 4)) ({p}ᶜ : Set Y) := by
  intro b hb hbp
  change normalPoint Y e p (G.radius p) b = p at hbp
  have hinside : normalCoordinate Y e p (G.radius p) b ∈ (e p).target := by
    simpa [normalCoordinate,boxBaseCoordinate] using G.base_inside p 1 b
  have h := (e p).right_inv hinside
  change e p (normalPoint Y e p (G.radius p) b) = e p p + G.radius p • PD06.clamped4 b at h
  rw [hbp] at h
  have hz : G.radius p • PD06.clamped4 b = 0 :=
    add_left_cancel (h.symm.trans (add_zero _).symm)
  exact hb ((clamped4_eq_zero_iff b).mp
    ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (G.radius_pos p))))

theorem normalBox_first_value (p : Y) (v : V 8) :
    (normalBoxMap Y e G p 1 v).val.1 = normalBoxBaseMap Y e G p (blockProj44 true v) := by
  change (e p).symm (boxBaseCoordinate Y e p (G.radius p) 1 (blockProj44 true v)) =
    normalPoint Y e p (G.radius p) (blockProj44 true v)
  simp [boxBaseCoordinate,normalPoint,normalCoordinate]

theorem normalBox_first_commutes (p : Y) :
    TopCat.ofHom (normalBoxMap Y e G p 1) ≫ tubeFirst T =
      TopCat.ofHom (blockProj44 true) ≫ TopCat.ofHom (normalBoxBaseMap Y e G p) := by
  ext v
  exact normalBox_first_value Y e G p v

theorem normalBox_base_off_point (p : Y) :
    MapsTo (normalBoxMap Y e G p 1) (offBlock true) (fun q : T => q.val.1 ≠ p) := by
  intro v hv
  change (normalBoxMap Y e G p 1 v).val.1 ≠ p
  rw [normalBox_first_value]
  exact normalBoxBaseMap_off_zero Y e G p hv

#print axioms modelPublicCubeClass8_readback
#print axioms normalBox_first_commutes
#print axioms normalBox_base_off_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
