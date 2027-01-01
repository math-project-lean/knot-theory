import AD05_T_1059.ActualCycleOnto
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)
/-- Lifts the GIVEN original small filling, not merely some homologous choice. -/
theorem actual_filling_injection (N : ℕ) (c : actualTotal K U N)
 (hc : actualTotalCycle K U N c) (z : (chains (smallSpecies K U)).X (N+1))
 (hz : ((chains (smallSpecies K U)).d (N+1) N).hom z = actualTotalE K U N c) :
 ∃ b : actualTotal K U (N+1), actualTotalD K U N b=c ∧ actualTotalE K U (N+1) b=z := by
 let s := actualTotalSection K U (N+1) z
 have hs : actualTotalE K U (N+1) s=z := actual_total_section_readback K U (N+1) z
 have hEs : actualTotalE K U N (actualTotalD K U N s)=actualTotalE K U N c :=
  (actual_total_augmentation_point K U N s).trans
   ((congrArg ((chains (smallSpecies K U)).d (N+1) N).hom hs).trans hz)
 have hr : actualTotalE K U N (c-actualTotalD K U N s)=0 :=
  ((actualTotalE K U N).map_sub c (actualTotalD K U N s)).trans
   ((congrArg (fun t => actualTotalE K U N c-t) hEs).trans (sub_self _))
 obtain ⟨b,hb,hDb⟩ := actual_finite_kernel_filling K U N (c-actualTotalD K U N s)
  (actual_total_cycle_sub_boundary K U N c s hc) hr
 refine ⟨s+b,?_,?_⟩
 · rw [(actualTotalD K U N).map_add,hDb]
   abel
 · exact ((actualTotalE K U (N+1)).map_add s b).trans
    ((congrArg₂ (fun x y => x+y) hs hb).trans (add_zero _))
#print axioms actual_filling_injection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
