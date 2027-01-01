import AD05_T_1059.ActualFiniteKernelFilling
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)
theorem actual_cycle_onto_succ (N : ℕ) (c : (chains (smallSpecies K U)).X (N+1))
 (hc : ((chains (smallSpecies K U)).d (N+1) N).hom c=0) :
 ∃ z : actualTotal K U (N+1), actualTotalD K U N z=0 ∧ actualTotalE K U (N+1) z=c := by
 let s := actualTotalSection K U (N+1) c
 have hs : actualTotalE K U (N+1) s=c := actual_total_section_readback K U (N+1) c
 have hw : actualTotalE K U N (actualTotalD K U N s)=0 :=
  (actual_total_augmentation_point K U N s).trans
   ((congrArg ((chains (smallSpecies K U)).d (N+1) N).hom hs).trans hc)
 obtain ⟨b,hb,hDb⟩ := actual_finite_kernel_filling K U N (actualTotalD K U N s)
  (actual_total_boundary_cycle K U N s) hw
 refine ⟨s-b,?_,?_⟩
 · exact ((actualTotalD K U N).map_sub s b).trans
    ((congrArg (fun t => actualTotalD K U N s-t) hDb).trans (sub_self _))
 · exact ((actualTotalE K U (N+1)).map_sub s b).trans
    ((congrArg₂ (fun x y => x-y) hs hb).trans (sub_zero _))
theorem actual_cycle_onto (N : ℕ) (c : (chains (smallSpecies K U)).X N)
 (hc : ((chains (smallSpecies K U)).d N (N-1)).hom c=0) :
 ∃ z : actualTotal K U N, actualTotalCycle K U N z ∧ actualTotalE K U N z=c := by
 cases N with
 | zero =>
   refine ⟨actualTotalSection K U 0 c,?_,actual_total_section_readback K U 0 c⟩
   exact ConcreteCategory.congr_hom (actual_total_chain_degree_zero K U (0-1)) _
 | succ N =>
   have heq : N+1-1=N := by omega
   rw [heq] at hc
   obtain ⟨z,hz,he⟩ := actual_cycle_onto_succ K U N c hc
   refine ⟨z,?_,he⟩
   unfold actualTotalCycle
   rw [heq]
   exact (ConcreteCategory.congr_hom (actual_total_chain_d K U N) z).trans hz
#print axioms actual_cycle_onto_succ
#print axioms actual_cycle_onto
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
