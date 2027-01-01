import P040ShuffleCubeEvaluation
import P040DG05BasisExt
import P040NormalBoxLinear

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set CategoryTheory DifferentialGeometry.Topology
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap SC24 TE03.PureAW PD04 P040DG05 P040DG11 DG07

def join44 : C(V 4 × V 4,V 8) :=
  ⟨originalPositiveProductCoordinates,originalPositiveProductCoordinates.continuous⟩

theorem join44_fst : TopCat.ofHom join44 ≫ TopCat.ofHom (blockProj44 false) =
    actualProductFst model4 model4 := by
  ext z i
  change (originalPositiveProductCoordinates.symm (originalPositiveProductCoordinates z)).1 i = z.1 i
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem join44_snd : TopCat.ofHom join44 ≫ TopCat.ofHom (blockProj44 true) =
    actualProductSnd model4 model4 := by
  ext z i
  change (originalPositiveProductCoordinates.symm (originalPositiveProductCoordinates z)).2 i = z.2 i
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem qPush_originalUnit {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ}
    (s : originalSimplex X k) :
    ((qPush f).f k).hom (originalUnit X s) = originalUnit Y (mapOriginalSimplex f s) := by
  exact ConcreteCategory.congr_hom (qPush_generator f k s) (ULift.up (1:ℚ))

theorem qPush_comp_degree {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    (qPush f).f k ≫ (qPush g).f k = (qPush (f ≫ g)).f k := by
  apply qChain_hom_ext
  intro s
  change ((qPush g).f k).hom (((qPush f).f k).hom (originalUnit X s)) =
    ((qPush (f ≫ g)).f k).hom (originalUnit X s)
  rw [qPush_originalUnit,qPush_originalUnit,qPush_originalUnit]
  rfl

theorem selectedSimplex_map {X Y : TopCat.{0}} (f : X ⟶ Y) {k n : ℕ}
    (s : originalSimplex X n) (a : ⦋k⦌ ⟶ ⦋n⦌) :
    mapOriginalSimplex f (selectedSimplex X s a) =
      selectedSimplex Y (mapOriginalSimplex f s) a := by
  exact congrArg (fun m => m s) ((TopCat.toSSet.map f).naturality a.op)

theorem qValue_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (A : (awQChains Y).X k ⟶ coeff) (s : originalSimplex X k) :
    qValue _ k ((qPush f).f k ≫ A) s = qValue _ k A (mapOriginalSimplex f s) := by
  change (A.hom (((qPush f).f k).hom (originalUnit X s))).down = _
  rw [qPush_originalUnit]
  rfl

def productCapCup44 (A B : (punctureQ 4).X 4 ⟶ coeff) :
    (awQChains (actualProduct model4 model4)).X 8 →ₗ[ℚ] ℚ :=
  (scalarCochain 4 B).comp (((qPush (actualProductSnd model4 model4)).f 4).hom.comp
    (rationalAWChains (actualProduct model4 model4) 4 4
      ((qPush (actualProductFst model4 model4)).f 4 ≫ absoluteNormal4 A)).hom)

theorem productCapCup44_eq_cross (A B : (punctureQ 4).X 4 ⟶ coeff) :
    productCapCup44 A B = crossScalar44 A B := by
  have h := qChain_hom_ext 8 (ModuleCat.ofHom (productCapCup44 A B))
    (ModuleCat.ofHom (crossScalar44 A B)) (fun s => ?_)
  · exact congrArg ModuleCat.Hom.hom h
  change scalarCochain 4 B (((qPush (actualProductSnd model4 model4)).f 4).hom
    ((rationalAWChains (actualProduct model4 model4) 4 4
      ((qPush (actualProductFst model4 model4)).f 4 ≫ absoluteNormal4 A)).hom
      (originalUnit (actualProduct model4 model4) s))) = _
  rw [rationalAW_unit,map_smul,map_smul,qPush_originalUnit,qValue_pullback,
    selectedSimplex_map,selectedSimplex_map]
  change _ * qValue _ 4 (absoluteNormal4 B) _ =
    qValue _ 8 (rationalCross44 model4 model4 (absoluteNormal4 A) (absoluteNormal4 B)) s
  exact (rationalCross44_value model4 model4 _ _ s).symm

def joinedCupScalar44 (A B : (punctureQ 4).X 4 ⟶ coeff) :
    (awQChains (TopCat.of (V 8))).X 8 →ₗ[ℚ] ℚ :=
  (scalarCochain 4 B).comp (((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom.comp
    (rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 A)).hom)

theorem joinedCupScalar44_join (A B : (punctureQ 4).X 4 ⟶ coeff)
    (c : (awQChains (actualProduct model4 model4)).X 8) :
    joinedCupScalar44 A B (((qPush (TopCat.ofHom join44)).f 8).hom c) =
      crossScalar44 A B c := by
  have front : (qPush (TopCat.ofHom join44)).f 4 ≫ normalCochain44 A =
      (qPush (actualProductFst model4 model4)).f 4 ≫ absoluteNormal4 A := by
    unfold normalCochain44 absoluteNormal4
    rw [←Category.assoc,←Category.assoc,qPush_comp_degree,join44_fst,Category.assoc]
  have back : (qPush (TopCat.ofHom join44)).f 4 ≫
      (qPush (TopCat.ofHom (blockProj44 true))).f 4 =
      (qPush (actualProductSnd model4 model4)).f 4 := by
    rw [qPush_comp_degree,join44_snd]
  have nat := ConcreteCategory.congr_hom
    (rationalAWChains_natural (TopCat.ofHom join44) 4 4 (normalCochain44 A)) c
  change (rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 A)).hom
      (((qPush (TopCat.ofHom join44)).f 8).hom c) =
    ((qPush (TopCat.ofHom join44)).f 4).hom
      ((rationalAWChains (actualProduct model4 model4) 4 4
        ((qPush (TopCat.ofHom join44)).f 4 ≫ normalCochain44 A)).hom c) at nat
  rw [front] at nat
  change scalarCochain 4 B (((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
    ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 A)).hom
      (((qPush (TopCat.ofHom join44)).f 8).hom c))) = _
  rw [nat]
  have hb := ConcreteCategory.congr_hom back
    ((rationalAWChains (actualProduct model4 model4) 4 4
      ((qPush (actualProductFst model4 model4)).f 4 ≫ absoluteNormal4 A)).hom c)
  change ((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
    (((qPush (TopCat.ofHom join44)).f 4).hom _) = _ at hb
  rw [hb]
  exact congrArg (fun f => f c) (productCapCup44_eq_cross A B)

def joinedShuffleCube44 : (awQChains (TopCat.of (V 8))).X 8 :=
  ((qPush (TopCat.ofHom join44)).f 8).hom
    ((actualShuffleBidegree model4 model4 4 4).hom (cubeQ 4 ⊗ₜ[ℚ] cubeQ 4))

theorem joinedShuffleCube44_value :
    joinedCupScalar44 (AD08.normalizedCochain AD08.retainedCocycle)
      (AD08.normalizedCochain AD08.retainedCocycle) joinedShuffleCube44 = 1 := by
  rw [joinedShuffleCube44,joinedCupScalar44_join,crossScalar44_shuffle_cubes,
    AD08_normal_coefficient_one,mul_one]

#print axioms joinedShuffleCube44_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
