import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalRelativeHomologyIso
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap.Absolute

theorem cap22_cycle (X : TopCat.{0}) (a : (awQChains X).X 2 ⟶ coeff)
    (ha : (awQChains X).d 3 2 ≫ a = 0) (z : (awQChains X).X 4) (hz : (awQChains X).d 4 3 z = 0) :
    (awQChains X).d 2 1 (rationalAWChains X 2 2 a z) = 0 := by
  have h := ConcreteCategory.congr_hom (awLeibniz21 X a) z
  change rationalAWChains X 2 1 a ((awQChains X).d 4 3 z) = rationalAWChains X 3 1 ((awQChains X).d 3 2 ≫ a) z +
    (awQChains X).d 2 1 (rationalAWChains X 2 2 a z) at h
  simpa [ha,hz] using h.symm

theorem cap22_homologous (X : TopCat.{0}) (a : (awQChains X).X 2 ⟶ coeff)
    (ha : (awQChains X).d 3 2 ≫ a = 0) (c : (awQChains X).X 5) :
    (awQChains X).d 3 2 (rationalAWChains X 2 3 a c) =
      rationalAWChains X 2 2 a ((awQChains X).d 5 4 c) := by
  have h := ConcreteCategory.congr_hom (awLeibniz22 X a) c
  change rationalAWChains X 2 2 a ((awQChains X).d 5 4 c) = rationalAWChains X 3 2 ((awQChains X).d 3 2 ≫ a) c +
    (awQChains X).d 3 2 (rationalAWChains X 2 3 a c) at h
  simpa [ha] using h.symm

theorem cap22_cohomologous (X : TopCat.{0}) (b : (awQChains X).X 1 ⟶ coeff)
    (z : (awQChains X).X 4) (hz : (awQChains X).d 4 3 z = 0) :
    (awQChains X).d 3 2 (rationalAWChains X 1 3 b z) =
      rationalAWChains X 2 2 ((awQChains X).d 2 1 ≫ b) z := by
  have h := ConcreteCategory.congr_hom (awLeibniz12 X b) z
  change rationalAWChains X 1 2 b ((awQChains X).d 4 3 z) = rationalAWChains X 2 2 ((awQChains X).d 2 1 ≫ b) z -
    (awQChains X).d 3 2 (rationalAWChains X 1 3 b z) at h
  exact (sub_eq_zero.mp (by simpa [hz] using h.symm)).symm
abbrev dualQ (X : TopCat.{0}) := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).obj (Opposite.op (awQChains X))

def relCoclass (X : TopCat.{0}) (a : (dualQ X).X 2) (ha : ((dualQ X).d 2 3).hom a = 0) :=
  ((dualQ X).homologyπ 2).hom ((dualQ X).moduleCatCyclesMk a 3 (by simp) ha)
def relCy4 (X : TopCat.{0}) (z : (awQChains X).X 4) (hz : ((awQChains X).d 4 3).hom z = 0) :=
  ((awQChains X).homologyπ 4).hom ((awQChains X).moduleCatCyclesMk z 3 (by simp) hz)
def capped (X : TopCat.{0}) (a : (dualQ X).X 2) (ha : ((dualQ X).d 2 3).hom a = 0)
    (z : (awQChains X).X 4) (hz : ((awQChains X).d 4 3).hom z = 0) : (awQChains X).homology 2 :=
  cyclass _ (rationalAWChains X 2 2 a z) (cap22_cycle X a ha z hz)

/-- The original degree-(2,4) rational cap respects both quotient relations,
rather than choosing a preferred cocycle or fundamental-cycle representative. -/
theorem capped_eq (X : TopCat.{0}) (a b : (dualQ X).X 2)
    (ha : ((dualQ X).d 2 3).hom a = 0) (hb : ((dualQ X).d 2 3).hom b = 0)
    (z w : (awQChains X).X 4) (hz : ((awQChains X).d 4 3).hom z = 0) (hw : ((awQChains X).d 4 3).hom w = 0)
    (hco : relCoclass X a ha = relCoclass X b hb) (hcy : relCy4 X z hz = relCy4 X w hw) :
    capped X a ha z hz = capped X b hb w hw := by
  obtain ⟨B,hB⟩ := ((dualQ X).moduleCat_homologyπ_eq_iff (n := 2) (m := 1) (by simp) _ _).mp hco
  obtain ⟨Z,hZ⟩ := ((awQChains X).moduleCat_homologyπ_eq_iff (n := 4) (m := 5) (by simp) _ _).mp hcy
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hB hZ
  change (awQChains X).d 2 1 ≫ B = a - b at hB
  change (awQChains X).d 5 4 Z = z - w at hZ
  apply ((awQChains X).moduleCat_homologyπ_eq_iff (n := 2) (m := 3) (by simp) _ _).mpr
  refine ⟨rationalAWChains X 1 3 B z + rationalAWChains X 2 3 b Z,?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk,map_add]
  rw [cap22_cohomologous X B z hz,cap22_homologous X b hb Z,hB,hZ,aw_sub,map_sub]
  change (rationalAWChains X 2 2 a z - rationalAWChains X 2 2 b z) +
    (rationalAWChains X 2 2 b z - rationalAWChains X 2 2 b w) = _
  abel

private theorem coReps (X : TopCat.{0}) (A : (dualQ X).homology 2) :
    ∃ a, ∃ h, relCoclass X a h = A :=
  (dualQ X).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
private theorem cyReps (X : TopCat.{0}) (Z : (awQChains X).homology 4) :
    ∃ z, ∃ h, relCy4 X z h = Z :=
  (awQChains X).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z

def capH24 (X : TopCat.{0}) (A : (dualQ X).homology 2) (Z : (awQChains X).homology 4) :
    (awQChains X).homology 2 :=
  capped X (coReps X A).choose (coReps X A).choose_spec.choose
    (cyReps X Z).choose (cyReps X Z).choose_spec.choose

theorem capH24_representatives (X : TopCat.{0}) (a : (dualQ X).X 2)
    (ha : ((dualQ X).d 2 3).hom a = 0) (z : (awQChains X).X 4) (hz : ((awQChains X).d 4 3).hom z = 0) :
    capH24 X (relCoclass X a ha) (relCy4 X z hz) = capped X a ha z hz := by
  apply capped_eq X
  · exact (coReps X _).choose_spec.choose_spec
  · exact (cyReps X _).choose_spec.choose_spec
#print axioms capped_eq
#print axioms capH24_representatives

#print axioms cap22_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap.Absolute
