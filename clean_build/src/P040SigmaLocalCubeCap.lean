import P040DG05RankTwoNormalized
import P040DG03ThomGauge

/-! The original literal four-cube is a genuine relative small cycle
for the normal/base supports, and its actual normalized cap projects to
the original literal two-cube, using the original rational coefficients. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07 PD04 P040DG03 P040DG05
open PD03Reentry1024

def planeModelPair : TopPair.{0} :=
  TopPair.ofSubset (X:=TopCat.of (V 2)) ({(0:V 2)}ᶜ : Set (V 2))
def normalFirstModelPair : TopPair.{0} :=
  TopPair.ofSubset (X:=TopCat.of (V 4)) ((blockZero false)ᶜ)
def normalFirstModelProjection : normalFirstModelPair ⟶ planeModelPair :=
  subsetMap (blockProj false) (fun _ hv => hv)

abbrev offBlock (b : Bool) : Set (V 4) := (blockZero b)ᶜ
abbrev modelSmallPair := PD03Reentry1024.unionSmallPair (TopCat.of (V 4)) (offBlock false) (offBlock true)
abbrev modelSmallChain := modelSmallPair.chainComplex coeff

theorem modelSmall_projection_kills (k : ℕ) (σ : integralSingularSimplex k (V 4))
    (hs : σ ∈ (PD05.ambientSmallDenominator (X:=TopCat.of (V 4))
      (blockZero false) (blockZero true)).obj _) :
    ((modelSmallPair.chainComplexπ coeff).f k).hom (unitQ k σ) = 0 := by
  let t : modelSmallPair.left.obj (Opposite.op ⦋k⦌) := ⟨σ,hs⟩
  have h := SSet.ι_chainComplexMap_f modelSmallPair.left modelSmallPair.right modelSmallPair.hom coeff t
  have v := ConcreteCategory.congr_hom h (ULift.up (1:ℚ))
  have z := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.Hom.f f k)
      (modelSmallPair.cokernelCoforkChainComplex coeff).condition)
      ((modelSmallPair.left.ιChainComplex t (R:=coeff)).hom (ULift.up (1:ℚ)))
  exact (congrArg ((modelSmallPair.chainComplexπ coeff).f k).hom v.symm).trans z

def modelSmallCube4 : modelSmallChain.X 4 :=
  ((modelSmallPair.chainComplexπ coeff).f 4).hom (cubeQ 4)

theorem modelSmallCube4_closed :
    (modelSmallChain.d 4 3).hom modelSmallCube4 = 0 := by
  have eq := ConcreteCategory.congr_hom ((modelSmallPair.chainComplexπ coeff).comm 4 3) (cubeQ 4)
  change (modelSmallChain.d 4 3).hom modelSmallCube4 =
    ((modelSmallPair.chainComplexπ coeff).f 3).hom
      (((awQChains (TopCat.of (V 4))).d 4 3).hom (cubeQ 4)) at eq
  rw [eq]
  change ((modelSmallPair.chainComplexπ coeff).f 3).hom
    (((awQChains (TopCat.of (V 4))).d 4 3).hom (fromIntegerBasis 4 (cubeChain 4 fourOriginal))) = 0
  rw [fromIntegerBasis_boundary,fourCube_chain_boundary,map_add,map_add]
  have z (b : Bool) : ((modelSmallPair.chainComplexπ coeff).f 3).hom
      (fromIntegerBasis 3 (fourFaceSum (if b then 4 else 0))) = 0 := by
    unfold fourFaceSum
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro π _
    rw [map_zsmul,map_zsmul,fromIntegerBasis_simplex,
      modelSmall_projection_kills _ _ (four_endpoint_small π b)]
    exact zsmul_zero _
  exact (congrArg₂ (·+·) (z false) (z true)).trans (zero_add _)

def modelSmallCube4Cycle : modelSmallChain.cycles 4 :=
  modelSmallChain.moduleCatCyclesMk modelSmallCube4 3 (by simp) modelSmallCube4_closed

def normalModelCochain : (relQ normalFirstModelPair).X 2 ⟶ coeff :=
  (pairChainMap normalFirstModelProjection).f 2 ≫ planeRationalNormalized

theorem normalModelCochain_closed : (relQ normalFirstModelPair).d 3 2 ≫ normalModelCochain = 0 :=
by
  unfold normalModelCochain
  rw [←Category.assoc,←(pairChainMap normalFirstModelProjection).comm,Category.assoc]
  change (pairChainMap normalFirstModelProjection).f 3 ≫
    (punctureQ 2).d 3 2 ≫ planeRationalNormalized = 0
  rw [planeRationalNormalized_closed,comp_zero]

theorem normalModelCochain_readback :
    pairπ normalFirstModelPair 2 ≫ normalModelCochain =
      normalCochain22 (planeRationalNormalized) := by
  unfold normalModelCochain
  rw [←Category.assoc,←pairπ_natural_f]
  rfl

def baseModelPair : TopPair.{0} := TopPair.ofSubset (X:=TopCat.of (V 4)) (offBlock true)
def baseModelProjection : baseModelPair ⟶
    planeModelPair :=
  subsetMap (blockProj true) (fun _ hv => hv)

/-- Exact chain readback through both genuine relative quotients. -/
theorem normalized_model_small_cap22 :
    ((pairChainMap baseModelProjection).f 2).hom
      ((unionCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain).hom modelSmallCube4) =
      ((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom (cubeQ 2) := by
  have h := ConcreteCategory.congr_hom
    (unionCap_readback (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain) (cubeQ 4)
  change (unionCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain).hom modelSmallCube4 =
    (outputCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual 2 2 normalModelCochain).hom (cubeQ 4) at h
  rw [h]
  unfold outputCap
  rw [PD01Data.actual.cap_eq]
  change ((pairChainMap baseModelProjection).f 2).hom
    ((pairπ baseModelPair 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2
        (pairπ normalFirstModelPair 2 ≫ normalModelCochain)).hom (cubeQ 4))) = _
  rw [normalModelCochain_readback]
  have hn := ConcreteCategory.congr_hom (pairπ_natural_f baseModelProjection 2)
    ((rationalAWChains (TopCat.of (V 4)) 2 2
      (normalCochain22 (planeRationalNormalized))).hom (cubeQ 4))
  change ((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom
    (((qPush (TopCat.ofHom (blockProj true))).f 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2
        (normalCochain22 (planeRationalNormalized))).hom (cubeQ 4))) =
    ((pairChainMap baseModelProjection).f 2).hom
      ((pairπ baseModelPair 2).hom
        ((rationalAWChains (TopCat.of (V 4)) 2 2
          (normalCochain22 (planeRationalNormalized))).hom (cubeQ 4))) at hn
  rw [←hn,actual_cap22_cube]

#print axioms modelSmallCube4_closed
#print axioms normalized_model_small_cap22
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
