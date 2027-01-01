import P040ShuffleSquareEvaluation
import P040ProductCubeCoordinateEvaluation
import P040SigmaNormalBoxLinear

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set CategoryTheory DifferentialGeometry.Topology
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap SC24 TE03.PureAW PD04 P040DG05 P040DG11 DG07
open P040ProductCube

def join22 : C(V 2 × V 2,V 4) :=
  ⟨P040SigmaModel.positiveProductCoordinates,P040SigmaModel.positiveProductCoordinates.continuous⟩

theorem join22_fst : TopCat.ofHom join22 ≫ TopCat.ofHom (blockProj false) =
    actualProductFst model2 model2 := by
  ext z i
  change (P040SigmaModel.positiveProductCoordinates.symm (P040SigmaModel.positiveProductCoordinates z)).1 i = z.1 i
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem join22_snd : TopCat.ofHom join22 ≫ TopCat.ofHom (blockProj true) =
    actualProductSnd model2 model2 := by
  ext z i
  change (P040SigmaModel.positiveProductCoordinates.symm (P040SigmaModel.positiveProductCoordinates z)).2 i = z.2 i
  rw [ContinuousLinearEquiv.symm_apply_apply]

def productCapCup22 (A B : (punctureQ 2).X 2 ⟶ coeff) :
    (awQChains (actualProduct model2 model2)).X 4 →ₗ[ℚ] ℚ :=
  (scalarCochain 2 B).comp (((qPush (actualProductSnd model2 model2)).f 2).hom.comp
    (rationalAWChains (actualProduct model2 model2) 2 2
      ((qPush (actualProductFst model2 model2)).f 2 ≫ absoluteNormal2 A)).hom)

theorem productCapCup22_eq_cross (A B : (punctureQ 2).X 2 ⟶ coeff) :
    productCapCup22 A B = crossScalar22 A B := by
  have h := qChain_hom_ext 4 (ModuleCat.ofHom (productCapCup22 A B))
    (ModuleCat.ofHom (crossScalar22 A B)) (fun s => ?_)
  · exact congrArg ModuleCat.Hom.hom h
  change scalarCochain 2 B (((qPush (actualProductSnd model2 model2)).f 2).hom
    ((rationalAWChains (actualProduct model2 model2) 2 2
      ((qPush (actualProductFst model2 model2)).f 2 ≫ absoluteNormal2 A)).hom
      (originalUnit (actualProduct model2 model2) s))) = _
  rw [rationalAW_unit,map_smul,map_smul,qPush_originalUnit,qValue_pullback,
    selectedSimplex_map,selectedSimplex_map]
  change _ * qValue _ 2 (absoluteNormal2 B) _ =
    qValue _ 4 (rationalCross22 model2 model2 (absoluteNormal2 A) (absoluteNormal2 B)) s
  exact (rationalCross22_value model2 model2 _ _ s).symm

def joinedCupScalar22 (A B : (punctureQ 2).X 2 ⟶ coeff) :
    (awQChains (TopCat.of (V 4))).X 4 →ₗ[ℚ] ℚ :=
  (scalarCochain 2 B).comp (((qPush (TopCat.ofHom (blockProj true))).f 2).hom.comp
    (rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 A)).hom)

theorem joinedCupScalar22_join (A B : (punctureQ 2).X 2 ⟶ coeff)
    (c : (awQChains (actualProduct model2 model2)).X 4) :
    joinedCupScalar22 A B (((qPush (TopCat.ofHom join22)).f 4).hom c) =
      crossScalar22 A B c := by
  have front : (qPush (TopCat.ofHom join22)).f 2 ≫ normalCochain22 A =
      (qPush (actualProductFst model2 model2)).f 2 ≫ absoluteNormal2 A := by
    unfold normalCochain22 absoluteNormal2
    rw [←Category.assoc,←Category.assoc,qPush_comp_degree,join22_fst,Category.assoc]
  have back : (qPush (TopCat.ofHom join22)).f 2 ≫
      (qPush (TopCat.ofHom (blockProj true))).f 2 =
      (qPush (actualProductSnd model2 model2)).f 2 := by
    rw [qPush_comp_degree,join22_snd]
  have nat := ConcreteCategory.congr_hom
    (rationalAWChains_natural (TopCat.ofHom join22) 2 2 (normalCochain22 A)) c
  change (rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 A)).hom
      (((qPush (TopCat.ofHom join22)).f 4).hom c) =
    ((qPush (TopCat.ofHom join22)).f 2).hom
      ((rationalAWChains (actualProduct model2 model2) 2 2
        ((qPush (TopCat.ofHom join22)).f 2 ≫ normalCochain22 A)).hom c) at nat
  rw [front] at nat
  change scalarCochain 2 B (((qPush (TopCat.ofHom (blockProj true))).f 2).hom
    ((rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 A)).hom
      (((qPush (TopCat.ofHom join22)).f 4).hom c))) = _
  rw [nat]
  have hb := ConcreteCategory.congr_hom back
    ((rationalAWChains (actualProduct model2 model2) 2 2
      ((qPush (actualProductFst model2 model2)).f 2 ≫ absoluteNormal2 A)).hom c)
  change ((qPush (TopCat.ofHom (blockProj true))).f 2).hom
    (((qPush (TopCat.ofHom join22)).f 2).hom _) = _ at hb
  rw [hb]
  exact congrArg (fun f => f c) (productCapCup22_eq_cross A B)

def joinedShuffleCube22 : (awQChains (TopCat.of (V 4))).X 4 :=
  ((qPush (TopCat.ofHom join22)).f 4).hom
    ((actualShuffleBidegree model2 model2 2 2).hom (cubeQ 2 ⊗ₜ[ℚ] cubeQ 2))

theorem joinedShuffleCube22_value :
    joinedCupScalar22 planeRationalNormalized
      planeRationalNormalized joinedShuffleCube22 = 1 := by
  rw [joinedShuffleCube22,joinedCupScalar22_join,crossScalar22_shuffle_cubes,
    planeRationalNormalized_one,mul_one]

#print axioms joinedShuffleCube22_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
