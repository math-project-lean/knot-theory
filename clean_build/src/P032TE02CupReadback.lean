import P032TE02SupportReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057 PD11

/-- Literal unnormalized Alexander–Whitney cup in degree `(1,1)`. -/
def originalDegreeOneCup (Y : TopCat.{0})
    (a b : (awQChains Y).X 1 ⟶ coeff) : (awQChains Y).X 2 ⟶ coeff :=
  PD01Data.actual.cap Y 1 1 a ≫ b

theorem originalDegreeOneCup_generator (Y : TopCat.{0})
    (a b : (awQChains Y).X 1 ⟶ coeff) (s : simplex Y 2) :
    (TopCat.toSSet.obj Y).ιChainComplex s ≫ originalDegreeOneCup Y a b =
      ((TopCat.toSSet.obj Y).ιChainComplex (awFaces Y 1 1 s).1 ≫ a) ≫
        ((TopCat.toSSet.obj Y).ιChainComplex (awFaces Y 1 1 s).2 ≫ b) := by
  rw [originalDegreeOneCup,←Category.assoc,PD01Data.actual.generator Y 1 1 a s]
  simp only [Category.assoc]

/-- Full-open local cap evaluation is the literal AW cup evaluation on
an original ambient cycle representing the same input homology class. -/
theorem local_full_open_cup_cycle (Y : TopCat.{0})
    (K : Set Y) (hK : IsClosed K)
    (a : (relQ (subsetPair Y Kᶜ)).X 1 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 2 1 ≫ a = 0)
    (b : ((awQChains Y).linearYonedaObj ℚ coeff).cycles 1)
    (v : (awQChains Y).homology 2) :
    ∃ z : (awQChains Y).cycles 2,
      ((awQChains Y).homologyπ 2).hom z = v ∧
      PD09.rationalUCT (awQChains Y) 1
          ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom b)
          (univHomologyEquiv Y 1
            ((actualLocalAbsoluteGradedCap Y K univ hK isOpen_univ (subset_univ K) 1 1 a ha).hom v)) =
        ((originalDegreeOneCup Y (pairπ (subsetPair Y Kᶜ) 1 ≫ a)
          ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom b)).hom
          (((awQChains Y).iCycles 2).hom z)).down := by
  let C := awQChains Y
  let L := actualLocalSmallChains Y K univ
  let F := SSet.chainComplexMap (unionSmallDenominator Y Kᶜ univ).ι coeff
  let I := qPush (subsetPair Y univ).hom
  let E := actualOrdinarySmallIso Y Kᶜ univ hK.isOpen_compl isOpen_univ
    (actual_support_open_cover Y K univ (subset_univ K)) 2
  have hE : E.hom = HomologicalComplex.homologyMap F 2 :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  obtain ⟨zs,hzs⟩ :=
    (ModuleCat.epi_iff_surjective (L.homologyπ 2)).mp inferInstance (E.inv.hom v)
  let z := (HomologicalComplex.cyclesMap F 2).hom zs
  have hz : (C.homologyπ 2).hom z = v := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F 2) zs
    change (HomologicalComplex.homologyMap F 2).hom ((L.homologyπ 2).hom zs) =
      (C.homologyπ 2).hom z at h
    rw [hzs,←hE] at h
    exact h.symm.trans (ConcreteCategory.congr_hom E.inv_hom_id v)
  obtain ⟨w,hw,hcw⟩ := actual_local_cycle_representative Y K univ 1 1 a ha zs
  let wy := (HomologicalComplex.cyclesMap I 1).hom w
  have hc : univHomologyEquiv Y 1
      ((actualLocalAbsoluteGradedCap Y K univ hK isOpen_univ (subset_univ K) 1 1 a ha).hom v) =
      (C.homologyπ 1).hom wy := by
    change (HomologicalComplex.homologyMap I 1).hom
      ((actualLocalGradedCap Y K univ 1 a ha 1).hom (E.inv.hom v)) = _
    rw [←hzs,hcw]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality I 1) w
  have hzv : (C.iCycles 2).hom z = (F.f 2).hom ((L.iCycles 2).hom zs) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F 2) zs
  have hwv : (C.iCycles 1).hom wy = (I.f 1).hom
      (((awQChains (subsetPair Y univ).left).iCycles 1).hom w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i I 1) w
  have raw : (C.iCycles 1).hom wy =
      (PD01Data.actual.cap Y 1 1 (pairπ (subsetPair Y Kᶜ) 1 ≫ a)).hom
        ((C.iCycles 2).hom z) := by
    rw [hwv,←hw,hzv]
    exact ConcreteCategory.congr_hom (actualLocalCapMap_readback Y K univ 1 1 a)
      ((L.iCycles 2).hom zs)
  refine ⟨z,hz,?_⟩
  rw [hc,PD09.rationalUCT_evaluation,raw]
  rfl

/-- The two ordinary cohomology classes and the ambient cycle below
are the exact inputs. This ties the proved nondegenerate cap pairing to
the literal front/back AW cup, with no replacement vector space. -/
theorem original_closed_cup_representatives (Y : TopCat.{0}) [T2Space Y] [CompactSpace Y]
    (A B : TopCat.singularCohomology coeff ℚ coeff Y 1)
    (v : (awQChains Y).homology 2) :
    ∃ (a b : ((awQChains Y).linearYonedaObj ℚ coeff).cycles 1)
      (z : (awQChains Y).cycles 2),
      ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom a = A) ∧
      ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom b = B) ∧
      (((awQChains Y).homologyπ 2).hom z = v) ∧
      PD09.rationalUCT (awQChains Y) 1 B (originalClosedCap Y 1 1 v A) =
        ((originalDegreeOneCup Y
          ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom a)
          ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom b)).hom
          (((awQChains Y).iCycles 2).hom z)).down := by
  let C := awQChains Y
  let D := C.linearYonedaObj ℚ coeff
  let U := TopCat.of (univ : Set Y)
  obtain ⟨K,c,hc⟩ := PD07Data.actual.representative U coeff 1 (ordinaryToFullOpenCompact Y 1 A)
  let M := imageCompactSupport Y univ K
  let P := subsetPair Y M.valᶜ
  let R := (relQ P).linearYonedaObj ℚ coeff
  let extended := (intrinsicCompactExtension Y univ isOpen_univ K 1).hom c
  obtain ⟨ar,har,hr⟩ := actualCoclass_representatives Y M.valᶜ 1 extended
  let ac := R.moduleCatCyclesMk ar 2 (by simp) har
  let a := (HomologicalComplex.cyclesMap (forgetQ P) 1).hom ac
  have hav : (D.iCycles 1).hom a = pairπ P 1 ≫ ar := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (forgetQ P) 1) ac
    change (D.iCycles 1).hom a = ((forgetQ P).f 1).hom ((R.iCycles 1).hom ac) at h
    have hv : (R.iCycles 1).hom ac = ar :=
      HomologicalComplex.iCycles_moduleCatCyclesMk R 1 ar 2 (by simp) har
    rw [hv] at h
    exact h
  have hac : (D.homologyπ 1).hom a = A := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (forgetQ P) 1) ac
    have h' : (D.homologyπ 1).hom a =
        (supportForget Y M.val 1).hom (actualCoclass Y M.valᶜ 1 ar har) := h.symm
    rw [hr] at h'
    rw [h']
    change (supportForget Y (imageCompactSupport Y univ K).val 1).hom
      ((intrinsicCompactExtension Y univ isOpen_univ K 1).hom c) = A
    rw [ordinary_support_extension_class,hc]
    exact (ordinaryToFullOpenCompact Y 1).symm_apply_apply A
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ 1)).mp inferInstance B
  obtain ⟨z,hz,hcup⟩ := local_full_open_cup_cycle Y M.val M.property.isClosed ar har b v
  have hcap : originalClosedCap Y 1 1 v A = univHomologyEquiv Y 1
      ((actualLocalAbsoluteGradedCap Y M.val univ M.property.isClosed isOpen_univ
        (subset_univ M.val) 1 1 ar har).hom v) := by
    change univHomologyEquiv Y 1
      (actualLocalGradedCompactCap Y univ isOpen_univ 1 1 v
        (ordinaryToFullOpenCompact Y 1 A)) = _
    rw [←hc,actual_local_graded_compact_representative]
    change univHomologyEquiv Y 1
      ((actualLocalGradedSupportClass Y M.val univ M.property.isClosed isOpen_univ
        (subset_univ M.val) 1 1 extended).hom v) = _
    rw [←hr,actual_local_graded_class_representative]
  refine ⟨a,b,z,hac,hb,hz,?_⟩
  rw [hcap,←hb,hav]
  exact hcup

#print axioms originalDegreeOneCup_generator
#print axioms local_full_open_cup_cycle
#print axioms original_closed_cup_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
