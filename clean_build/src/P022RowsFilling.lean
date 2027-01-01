import P022RowsBasic
import P022HomologicalRelativeCycle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Rows
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Relative

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

theorem rowFilling_of_cells (h : K ≤ L) [Finite ι]
    (cells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=ι) (p+1)),
      QuasiIso (cellInclusion U h l)) :
    ∀ (p q : ℕ) (y : actualOrderedRow L U (p+1) q),
      (∃ a : actualOrderedRow K U (p+1) (q-1),
        (actualVertical L U (p+1) q (q-1)).hom y =
          (rowInclusion U h (p+1) (q-1)).hom a) →
      ∃ (x : actualOrderedRow K U (p+1) q)
        (b : actualOrderedRow L U (p+1) (q+1)),
        y = (rowInclusion U h (p+1) q).hom x +
          (actualVertical L U (p+1) (q+1) q).hom b := by
  classical
  intro p q y hy
  letI : Finite (actualOrderedLabels (ι:=ι) (p+1)) :=
    Finite.of_injective
      (fun l : actualOrderedLabels (ι:=ι) (p+1) => (l : Fin (p+1) → ι))
      DFunLike.coe_injective
  letI : Fintype (actualOrderedLabels (ι:=ι) (p+1)) := Fintype.ofFinite _
  obtain ⟨a,ha⟩ := hy
  have each : ∀ l : actualOrderedLabels (ι:=ι) (p+1),
      ∃ (x : (chains (actualIntersectionSpecies K U l)).X q)
        (b : (chains (actualIntersectionSpecies L U l)).X (q+1)),
        (rowProjection U L (p+1) q l).hom y =
          ((cellInclusion U h l).f q).hom x +
          ((chains (actualIntersectionSpecies L U l)).d (q+1) q).hom b := by
    intro l
    letI := cells p l
    have hlocal : ∃ a' : (chains (actualIntersectionSpecies K U l)).X (q-1),
        ((chains (actualIntersectionSpecies L U l)).d q (q-1)).hom
          ((rowProjection U L (p+1) q l).hom y) =
        ((cellInclusion U h l).f (q-1)).hom a' := by
      refine ⟨(rowProjection U K (p+1) (q-1) l).hom a, ?_⟩
      have hv := ConcreteCategory.congr_hom (vertical_projection U L (p+1) q (q-1) l) y
      have hi := ConcreteCategory.congr_hom (inclusion_projection U h (p+1) (q-1) l) a
      exact hv.symm.trans ((congrArg (rowProjection U L (p+1) (q-1) l).hom ha).trans hi)
    apply P022Homological.relative_cycle_lift_of_quasiIso (cellInclusion U h l)
      (fun r => ?_) q ((rowProjection U L (p+1) q l).hom y) hlocal
    apply (ModuleCat.mono_iff_injective _).mp
    change Mono ((sigmaConst.obj rationalCoeff).map
      ((SSet.Subcomplex.homOfLE (intersectionLE U h l)).app (Opposite.op ⦋r⦌)))
    infer_instance
  choose xs bs he using each
  refine ⟨∑ l, (rowInjection U K (p+1) q l).hom (xs l),
    ∑ l, (rowInjection U L (p+1) (q+1) l).hom (bs l), ?_⟩
  calc
    y = ∑ l, (rowInjection U L (p+1) q l).hom
        ((rowProjection U L (p+1) q l).hom y) := (row_reassemble U L (p+1) q y).symm
    _ = ∑ l, (rowInjection U L (p+1) q l).hom
        (((cellInclusion U h l).f q).hom (xs l) +
        ((chains (actualIntersectionSpecies L U l)).d (q+1) q).hom (bs l)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [he l]
    _ = _ := by
      simp only [map_add, Finset.sum_add_distrib, map_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro l hl
        exact (ConcreteCategory.congr_hom (inclusion_injection U h (p+1) q l) (xs l)).symm
      · apply Finset.sum_congr rfl
        intro l hl
        exact (ConcreteCategory.congr_hom (vertical_injection U L (p+1) (q+1) q l) (bs l)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Rows
