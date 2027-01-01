import P040TubePointExcision

/-! The independent original product class and the actual positive local
normal-first box have the same point-supported class by excision. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap DG07 PD03Reentry1024 P040DG06 PD04 P040DG11

lemma pairChain_quotient_natural {P Q : TopPair.{0}} (f : P ⟶ Q) :
    qPush (TopPair.Hom.fst f) ≫ forgetChain Q = forgetChain P ≫ pairChainMap f := by
  apply HomologicalComplex.Hom.ext
  funext k
  exact pairπ_natural_f f k

lemma pushChain_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    qPush f ≫ qPush g = qPush (f ≫ g) := by
  let F := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
  exact (F.map_comp f g).symm

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 4)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def normalBoxFullMap (p : Y) : modelFullPair ⟶ TopPair.toSSetPair.obj (tubePointFullPair Y T p) :=
  unionFullMap (TopCat.ofHom (normalBoxMap Y e G p 1))
    (normalBox_off_normal Y e G p 1) (normalBox_base_off_point Y e G p)

def normalBoxFullChain (p : Y) := SSetPair.chainComplexMap (normalBoxFullMap Y e G p) coeff

def normalBoxPointPair (p : Y) :=
  P040DG11.Coefficient.supportMapPair ({(0:V 8)} : Set (V 8)) ({(p,p)} : Set (Y × Y))
    (normalBoxAmbientMap Y e G p) (normalBoxAmbient_avoids Y e G p)

theorem normalBoxFullAmbient_chain (p : Y) :
    normalBoxFullChain Y e G p ≫ pairChainMap (tubePointAmbient Y T p) =
    modelFullToPuncture8 ≫ pairChainMap (normalBoxPointPair Y e G p) := by
  apply (cancel_epi (modelFullPair.chainComplexπ coeff)).mp
  have hb := SSetPair.chainComplexπ_naturality coeff (normalBoxFullMap Y e G p)
  change qPush (TopCat.ofHom (normalBoxMap Y e G p 1)) ≫ forgetChain (tubePointFullPair Y T p) =
    modelFullPair.chainComplexπ coeff ≫ normalBoxFullChain Y e G p at hb
  calc
    _ = qPush (TopCat.ofHom (normalBoxMap Y e G p 1)) ≫
        (forgetChain (tubePointFullPair Y T p) ≫ pairChainMap (tubePointAmbient Y T p)) := by
      rw [←Category.assoc,←hb,Category.assoc]
    _ = (qPush (TopCat.ofHom (normalBoxMap Y e G p 1)) ≫ qPush (TopPair.Hom.fst (tubePointAmbient Y T p))) ≫
        forgetChain (PD05.supportPair ({(p,p)} : Set (Y × Y))) := by
      rw [←pairChain_quotient_natural,←Category.assoc]
    _ = qPush (TopPair.Hom.fst (normalBoxPointPair Y e G p)) ≫ forgetChain (PD05.supportPair ({(p,p)} : Set (Y × Y))) := by
      rw [pushChain_comp]
      rfl
    _ = forgetChain (PD05.supportPair ({(0:V 8)} : Set (V 8))) ≫ pairChainMap (normalBoxPointPair Y e G p) :=
      pairChain_quotient_natural _
    _ = _ := by rw [←Category.assoc,modelFullToPuncture8_π]

def normalBoxFullClass (p : Y) : (relQ (tubePointFullPair Y T p)).homology 8 :=
  (HomologicalComplex.homologyMap (normalBoxFullChain Y e G p) 8).hom modelPublicCubeClass8

include ec in
theorem normalBoxFullClass_positive (p : Y) :
    (TopPair.singularHomologyMap (tubePointAmbient Y T p) coeff 8).hom
      (normalBoxFullClass Y e G p) =
    PD05.primitivePointOrientation 8 literalEightClass (boxProductChart Y e)
      (boxProductChart_mem Y e ec) (p,p) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 8
  have h := congrArg H.map (normalBoxFullAmbient_chain Y e G p)
  rw [H.map_comp,H.map_comp] at h
  have hh := ConcreteCategory.congr_hom h modelPublicCubeClass8
  change (TopPair.singularHomologyMap (tubePointAmbient Y T p) coeff 8).hom
      (normalBoxFullClass Y e G p) =
    (TopPair.singularHomologyMap (normalBoxPointPair Y e G p) coeff 8).hom
      ((HomologicalComplex.homologyMap modelFullToPuncture8 8).hom modelPublicCubeClass8) at hh
  rw [literalEight_rational_model] at hh
  exact hh.trans (normalBox_original_positive8 Y e ec G p)

theorem positiveProduct_local_box
    (hT : IsOpen T) (p : Y) (hp : (p,p) ∈ T)
    (Z : (relQ (tubeDiagonalPair T)).homology 8)
    (positive : (TopPair.singularHomologyMap (tubeAmbientPoint Y T p) coeff 8).hom Z =
      PD05.primitivePointOrientation 8 literalEightClass (boxProductChart Y e)
        (boxProductChart_mem Y e ec) (p,p)) :
    (TopPair.singularHomologyMap (tubeRelativeFull Y T p) coeff 8).hom Z =
      normalBoxFullClass Y e G p := by
  letI := tubePointAmbient_isIso Y T hT p hp 8
  apply (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap (tubePointAmbient Y T p) coeff 8)).mp inferInstance
  have h := congrArg (TopPair.singularHomologyFunctor coeff 8).map (tubeRelativeFull_factor Y T p)
  rw [Functor.map_comp] at h
  exact (ConcreteCategory.congr_hom h Z).trans
    (positive.trans (normalBoxFullClass_positive Y e ec G p).symm)

#print axioms normalBoxFullAmbient_chain
#print axioms normalBoxFullClass_positive
#print axioms positiveProduct_local_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
