import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Compactness.Lindelof

/-! Global equality from actual local restricted chart measures. The
open cover may be infinite; a Lindelöf subcover suffices. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set MeasureTheory
namespace P053.LocalMeasureUniqueness
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [LindelofSpace X]
  (μ ν : Measure X)

theorem of_open_cover (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (heq : ∀ i, μ.restrict (U i) = ν.restrict (U i)) : μ = ν := by
  have hU : (univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i,hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨J,hJ,hJU⟩ := isLindelof_univ.elim_countable_subcover U hopen hU
  have hcoverJ : (⋃ i ∈ J, U i) = univ :=
    Subset.antisymm (subset_univ _) hJU
  exact Measure.ext_of_biUnion_eq_univ hJ hcoverJ (fun i _ => heq i)

theorem of_locally_restrict_eq
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ.restrict U = ν.restrict U) :
    μ = ν := by
  choose U ho hx he using h
  exact of_open_cover μ ν U ho (fun x => ⟨x,hx x⟩) he

#print axioms of_open_cover
#print axioms of_locally_restrict_eq
end P053.LocalMeasureUniqueness
