import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11InteriorCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11ForgetSupport

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057

/-- Rechecked original PD081057LocalOriginalFidelityV2 proof on the jointly
verified V019 owners.  The graded degree-(2,2) operator has the same three
actual chain maps as the original degree-two short complex. -/
theorem local_absolute_original (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    actualLocalAbsoluteCap22 Y K U hK hU inside a ha ≫
      HomologicalComplex.homologyMap (qPush (subsetPair Y U).hom) 2 =
    HomologicalComplex.homologyMap
      ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplexπ coeff) 4 ≫
        originalRelativeCapHom (subsetPair Y Kᶜ) a ha := by
  let F := SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff
  have he : (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
      (actual_support_open_cover Y K U inside) 4).hom =
      HomologicalComplex.homologyMap F 4 :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  have : IsIso (HomologicalComplex.homologyMap F 4) := by rw [← he]; infer_instance
  apply (cancel_epi (HomologicalComplex.homologyMap F 4)).mp
  rw [← Category.assoc,actual_local_absolute_small_readback,
    ← actual_local_cap_homology_readback]
  simp only [F,actualLocalToRelative,HomologicalComplex.homologyMap_comp,Category.assoc]

theorem local_support_original_capH24 (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : supportCohomology Y coeff K 2) (v : (awQChains Y).homology 4) :
    (HomologicalComplex.homologyMap (qPush (subsetPair Y U).hom) 2).hom
      ((actualLocalSupportClass22 Y K U hK hU inside a).hom v) =
        capH24 (PD05.supportPair K) a ((PD06.absoluteRestriction Y 4 K).hom v) := by
  obtain ⟨b,hb,rfl⟩ := actualCoclass_representatives Y Kᶜ 2 a
  rw [actual_local_support_class_representative]
  have he := ConcreteCategory.congr_hom (local_absolute_original Y K U hK hU inside b hb) v
  calc
    _ = (originalRelativeCapHom (subsetPair Y Kᶜ) b hb).hom
        ((HomologicalComplex.homologyMap
          ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplexπ coeff) 4).hom v) := he
    _ = capH24 (subsetPair Y Kᶜ) (relCoclass (subsetPair Y Kᶜ) b hb)
        ((HomologicalComplex.homologyMap
          ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplexπ coeff) 4).hom v) :=
      originalRelativeCapHom_eq_capH24 _ _ _ _
    _ = _ := by
      rw [original_absoluteRestriction_projection]
      rfl

theorem local_graded_support_two (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : supportCohomology Y coeff K 2) :
    actualLocalGradedSupportClass Y K U hK hU inside 2 2 a =
      actualLocalSupportClass22 Y K U hK hU inside a := rfl

/-- Literal rational Alexander–Whitney cap readback in the ambient double,
proved before taking any compact-support colimit or applying PD10. -/
theorem local_graded_support_absolute (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : supportCohomology Y coeff K 2) (v : (awQChains Y).homology 4) :
    (HomologicalComplex.homologyMap (qPush (subsetPair Y U).hom) 2).hom
      ((actualLocalGradedSupportClass Y K U hK hU inside 2 2 a).hom v) =
      Absolute.capH24 Y ((supportForget Y K 2).hom a) v := by
  rw [local_graded_support_two,local_support_original_capH24]
  rw [original_absoluteRestriction_projection]
  exact (absolute_cap_forget_support (subsetPair Y Kᶜ) a v).symm

#print axioms local_graded_support_two
#print axioms local_graded_support_absolute
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
