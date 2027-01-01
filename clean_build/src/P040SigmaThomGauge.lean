import P040SigmaNormalGeometry

/-! Exact conversion of equality to the original positive rank-two model class into
the original degree-one coboundary gauge required by the fixed receiver. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap DG07

def cohomologyClass2 (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) : (dualQ P).homology 2 :=
  ((dualQ P).homologyπ 2).hom ((dualQ P).moduleCatCyclesMk a 3 (by simp) ha)

theorem cohomologyClass2_eq_iff (P : TopPair.{0})
    (a b : (relQ P).X 2 ⟶ coeff)
    (ha : ((dualQ P).d 2 3).hom a = 0) (hb : ((dualQ P).d 2 3).hom b = 0) :
    cohomologyClass2 P a ha = cohomologyClass2 P b hb ↔
      ∃ β : (relQ P).X 1 ⟶ coeff, a = b + (relQ P).d 2 1 ≫ β := by
  rw [cohomologyClass2,cohomologyClass2,
    (dualQ P).moduleCat_homologyπ_eq_iff (by simp : (ComplexShape.up ℕ).prev 2 = 1)]
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  constructor
  · rintro ⟨β,hβ⟩
    refine ⟨β,?_⟩
    change (relQ P).d 2 1 ≫ β = a - b at hβ
    exact (sub_eq_iff_eq_add.mp hβ.symm).trans (add_comm _ _)
  · rintro ⟨β,hβ⟩
    refine ⟨β,?_⟩
    change (relQ P).d 2 1 ≫ β = a - b
    rw [hβ,add_sub_cancel_left]

theorem pullbackCochain2_closed {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 2) (ha : ((dualQ Q).d 2 3).hom a = 0) :
    ((dualQ P).d 2 3).hom ((pairChainMap f).f 2 ≫ a) = 0 := by
  have h := ConcreteCategory.congr_hom ((TopPair.singularCochainComplexMap
    (R:=coeff) (k:=ℚ) (M:=coeff) f).comm 2 3) a
  change ((dualQ P).d 2 3).hom ((pairChainMap f).f 2 ≫ a) =
    (pairChainMap f).f 3 ≫ ((dualQ Q).d 2 3).hom a at h
  rw [ha,CategoryTheory.Limits.comp_zero] at h
  exact h

theorem pullbackCochain2_class {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 2) (ha : ((dualQ Q).d 2 3).hom a = 0) :
    cohomologyClass2 P ((pairChainMap f).f 2 ≫ a) (pullbackCochain2_closed f a ha) =
      (TopPair.singularCohomologyMap f 2).hom (cohomologyClass2 Q a ha) := by
  exact (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (TopPair.singularCochainComplexMap (R:=coeff) (k:=ℚ) (M:=coeff) f)
      a 3 (by simp) ha).symm

theorem plane_model_closed :
    ((dualQ planeModelPair).d 2 3).hom P040DG05.planeRationalNormalized = 0 :=
  P040DG05.planeRationalNormalized_closed

def planeNormalizedClass : (dualQ planeModelPair).homology 2 :=
  cohomologyClass2 planeModelPair P040DG05.planeRationalNormalized plane_model_closed

#print axioms cohomologyClass2_eq_iff
#print axioms pullbackCochain2_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
