import P040DG06NormalBoxHomotopy
import P040DG05AD08Cap

/-! The original literal eight-cube is a genuine relative small cycle
for the normal/base supports, and its actual normalized cap projects to
the original literal four-cube, using the original rational coefficients. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap DG07 PD04 P040DG03 P040DG05
open PD03Reentry1024

abbrev offBlock (b : Bool) : Set (V 8) := (blockZero44 b)ᶜ
abbrev modelSmallPair := PD03Reentry1024.unionSmallPair (TopCat.of (V 8)) (offBlock false) (offBlock true)
abbrev modelSmallChain := modelSmallPair.chainComplex coeff

theorem modelSmall_projection_kills (k : ℕ) (σ : integralSingularSimplex k (V 8))
    (hs : σ ∈ (PD05.ambientSmallDenominator (X:=TopCat.of (V 8))
      (blockZero44 false) (blockZero44 true)).obj _) :
    ((modelSmallPair.chainComplexπ coeff).f k).hom (unitQ k σ) = 0 := by
  let t : modelSmallPair.left.obj (Opposite.op ⦋k⦌) := ⟨σ,hs⟩
  have h := SSet.ι_chainComplexMap_f modelSmallPair.left modelSmallPair.right modelSmallPair.hom coeff t
  have v := ConcreteCategory.congr_hom h (ULift.up (1:ℚ))
  have z := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.Hom.f f k)
      (modelSmallPair.cokernelCoforkChainComplex coeff).condition)
      ((modelSmallPair.left.ιChainComplex t (R:=coeff)).hom (ULift.up (1:ℚ)))
  exact (congrArg ((modelSmallPair.chainComplexπ coeff).f k).hom v.symm).trans z

def modelSmallCube8 : modelSmallChain.X 8 :=
  ((modelSmallPair.chainComplexπ coeff).f 8).hom (cubeQ 8)

theorem modelSmallCube8_closed :
    (modelSmallChain.d 8 7).hom modelSmallCube8 = 0 := by
  have eq := ConcreteCategory.congr_hom ((modelSmallPair.chainComplexπ coeff).comm 8 7) (cubeQ 8)
  change (modelSmallChain.d 8 7).hom modelSmallCube8 =
    ((modelSmallPair.chainComplexπ coeff).f 7).hom
      (((awQChains (TopCat.of (V 8))).d 8 7).hom (cubeQ 8)) at eq
  rw [eq]
  change ((modelSmallPair.chainComplexπ coeff).f 7).hom
    (((awQChains (TopCat.of (V 8))).d 8 7).hom (fromIntegerBasis 8 (cubeChain 8 eightOriginal))) = 0
  rw [fromIntegerBasis_boundary,eightCube_chain_boundary,map_add,map_add]
  have z (b : Bool) : ((modelSmallPair.chainComplexπ coeff).f 7).hom
      (fromIntegerBasis 7 (eightFaceSum (if b then 8 else 0))) = 0 := by
    unfold eightFaceSum
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro π _
    rw [map_zsmul,map_zsmul,fromIntegerBasis_simplex,
      modelSmall_projection_kills _ _ (eight_endpoint_small π b)]
    exact zsmul_zero _
  exact (congrArg₂ (·+·) (z false) (z true)).trans (zero_add _)

def modelSmallCube8Cycle : modelSmallChain.cycles 8 :=
  modelSmallChain.moduleCatCyclesMk modelSmallCube8 7 (by simp) modelSmallCube8_closed

def normalModelCochain : (relQ normalFirstModelPair).X 4 ⟶ coeff :=
  (pairChainMap normalFirstModelProjection).f 4 ≫ AD08.normalizedCochain AD08.retainedCocycle

theorem normalModelCochain_closed : (relQ normalFirstModelPair).d 5 4 ≫ normalModelCochain = 0 :=
  pullbackCochain4_closed normalFirstModelProjection _ AD08_model_closed

theorem normalModelCochain_readback :
    pairπ normalFirstModelPair 4 ≫ normalModelCochain =
      normalCochain44 (AD08.normalizedCochain AD08.retainedCocycle) := by
  unfold normalModelCochain
  rw [←Category.assoc,←pairπ_natural_f]
  rfl

def baseModelPair : TopPair.{0} := TopPair.ofSubset (X:=TopCat.of (V 8)) (offBlock true)
def baseModelProjection : baseModelPair ⟶
    KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair.ambientFourPuncturedPair :=
  subsetMap (blockProj44 true) (fun _ hv => hv)

/-- Exact chain readback through both genuine relative quotients. -/
theorem normalized_model_small_cap44 :
    ((pairChainMap baseModelProjection).f 4).hom
      ((unionCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4 4 normalModelCochain).hom modelSmallCube8) =
      ((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom (cubeQ 4) := by
  have h := ConcreteCategory.congr_hom
    (unionCap_readback (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 4 normalModelCochain) (cubeQ 8)
  change (unionCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4 4 normalModelCochain).hom modelSmallCube8 =
    (outputCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual 4 4 normalModelCochain).hom (cubeQ 8) at h
  rw [h]
  unfold outputCap
  rw [PD01Data.actual.cap_eq]
  change ((pairChainMap baseModelProjection).f 4).hom
    ((pairπ baseModelPair 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4
        (pairπ normalFirstModelPair 4 ≫ normalModelCochain)).hom (cubeQ 8))) = _
  rw [normalModelCochain_readback]
  have hn := ConcreteCategory.congr_hom (pairπ_natural_f baseModelProjection 4)
    ((rationalAWChains (TopCat.of (V 8)) 4 4
      (normalCochain44 (AD08.normalizedCochain AD08.retainedCocycle))).hom (cubeQ 8))
  change ((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom
    (((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4
        (normalCochain44 (AD08.normalizedCochain AD08.retainedCocycle))).hom (cubeQ 8))) =
    ((pairChainMap baseModelProjection).f 4).hom
      ((pairπ baseModelPair 4).hom
        ((rationalAWChains (TopCat.of (V 8)) 4 4
          (normalCochain44 (AD08.normalizedCochain AD08.retainedCocycle))).hom (cubeQ 8))) at hn
  rw [←hn,AD08_actual_cap44_cube]

#print axioms modelSmallCube8_closed
#print axioms normalized_model_small_cap44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
