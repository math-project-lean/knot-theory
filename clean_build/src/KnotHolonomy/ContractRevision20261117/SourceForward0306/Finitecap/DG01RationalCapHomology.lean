import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CapHomologyLaws
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap

abbrev dualQ (P : TopPair.{0}) := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).obj (Opposite.op (relQ P))

def relCoclass (P : TopPair.{0}) (a : (dualQ P).X 2) (ha : ((dualQ P).d 2 3).hom a = 0) :=
  ((dualQ P).homologyπ 2).hom ((dualQ P).moduleCatCyclesMk a 3 (by simp) ha)
def relCy4 (P : TopPair.{0}) (z : (relQ P).X 4) (hz : ((relQ P).d 4 3).hom z = 0) :=
  ((relQ P).homologyπ 4).hom ((relQ P).moduleCatCyclesMk z 3 (by simp) hz)
def capped (P : TopPair.{0}) (a : (dualQ P).X 2) (ha : ((dualQ P).d 2 3).hom a = 0)
    (z : (relQ P).X 4) (hz : ((relQ P).d 4 3).hom z = 0) : (awQChains P.right).homology 2 :=
  cyclass _ (relativeAWChains P 2 2 a z) (cap22_cycle P a ha z hz)

/-- The original degree-(2,4) rational cap respects both quotient relations,
rather than choosing a preferred cocycle or fundamental-cycle representative. -/
theorem capped_eq (P : TopPair.{0}) (a b : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) (hb : ((dualQ P).d 2 3).hom b = 0)
    (z w : (relQ P).X 4) (hz : ((relQ P).d 4 3).hom z = 0) (hw : ((relQ P).d 4 3).hom w = 0)
    (hco : relCoclass P a ha = relCoclass P b hb) (hcy : relCy4 P z hz = relCy4 P w hw) :
    capped P a ha z hz = capped P b hb w hw := by
  obtain ⟨B,hB⟩ := ((dualQ P).moduleCat_homologyπ_eq_iff (n := 2) (m := 1) (by simp) _ _).mp hco
  obtain ⟨Z,hZ⟩ := ((relQ P).moduleCat_homologyπ_eq_iff (n := 4) (m := 5) (by simp) _ _).mp hcy
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hB hZ
  change (relQ P).d 2 1 ≫ B = a - b at hB
  change (relQ P).d 5 4 Z = z - w at hZ
  apply ((awQChains P.right).moduleCat_homologyπ_eq_iff (n := 2) (m := 3) (by simp) _ _).mpr
  refine ⟨relativeAWChains P 1 3 B z + relativeAWChains P 2 3 b Z,?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk,map_add]
  rw [cap22_cohomologous P B z hz,cap22_homologous P b hb Z,hB,hZ,relAW_sub,map_sub]
  change (relativeAWChains P 2 2 a z - relativeAWChains P 2 2 b z) +
    (relativeAWChains P 2 2 b z - relativeAWChains P 2 2 b w) = _
  abel

private theorem coReps (P : TopPair.{0}) (A : (dualQ P).homology 2) :
    ∃ a, ∃ h, relCoclass P a h = A :=
  (dualQ P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
private theorem cyReps (P : TopPair.{0}) (Z : (relQ P).homology 4) :
    ∃ z, ∃ h, relCy4 P z h = Z :=
  (relQ P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z

def capH24 (P : TopPair.{0}) (A : (dualQ P).homology 2) (Z : (relQ P).homology 4) :
    (awQChains P.right).homology 2 :=
  capped P (coReps P A).choose (coReps P A).choose_spec.choose
    (cyReps P Z).choose (cyReps P Z).choose_spec.choose

theorem capH24_representatives (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) (z : (relQ P).X 4) (hz : ((relQ P).d 4 3).hom z = 0) :
    capH24 P (relCoclass P a ha) (relCy4 P z hz) = capped P a ha z hz := by
  apply capped_eq P
  · exact (coReps P _).choose_spec.choose_spec
  · exact (cyReps P _).choose_spec.choose_spec
#print axioms capped_eq
#print axioms capH24_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
