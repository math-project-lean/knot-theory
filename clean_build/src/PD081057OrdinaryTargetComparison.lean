import PD081057OrdinaryTargetJoint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01

def actualOrdinarySmallIso (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = univ) (n : ℕ) :
    (actualOrdinarySmallRow X U V).X₃.homology n ≅ ((TopCat.toSSet.obj X).chainComplex coeff).homology n :=
  TauCeti.smallSingularHomologyIso coeff ![U,V]
    (by
      intro i
      fin_cases i
      · exact hU
      · exact hV)
    (by
      rw [← cover]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_union]) n

def actualOrdinaryBoundary (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = univ) (q : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex coeff).homology (q+1) ⟶ (actualOrdinarySmallRow X U V).X₁.homology q :=
  (actualOrdinarySmallIso X U V hU hV cover (q+1)).inv ≫
    (actual_ordinary_small_exact X U V).δ (q+1) q (by simp)

theorem actual_ordinary_boundary_small (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = univ) (q : ℕ) :
    (actualOrdinarySmallIso X U V hU hV cover (q+1)).hom ≫
      actualOrdinaryBoundary X U V hU hV cover q =
      (actual_ordinary_small_exact X U V).δ (q+1) q (by simp) := by
  simp only [actualOrdinaryBoundary, Iso.hom_inv_id_assoc]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
