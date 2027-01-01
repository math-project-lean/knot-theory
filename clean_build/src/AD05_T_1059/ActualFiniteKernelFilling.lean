import AD05_T_1059.ActualChaseStepV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)
theorem actual_finite_kernel_filling (N : ℕ) (c : actualTotal K U N)
 (hc : actualTotalCycle K U N c) (he : actualTotalE K U N c=0) :
 ∃ b : actualTotal K U (N+1), actualTotalE K U (N+1) b=0 ∧ actualTotalD K U N b=c := by
 have hh : ∀ r, r≤N+1 → ∃ b : actualTotal K U (N+1),
   actualTotalE K U (N+1) b=0 ∧ actualLowerZero K U N (c-actualTotalD K U N b) r := by
  intro r
  induction r with
  | zero =>
    intro hr
    refine ⟨0,(actualTotalE K U (N+1)).map_zero,?_⟩
    intro a ha
    omega
  | succ r ih =>
    intro hr
    obtain ⟨b,hb,hpre⟩ := ih (by omega)
    have hcy := actual_total_cycle_sub_boundary K U N c b hc
    have hep := actual_total_epsilon_sub_boundary K U N c b he hb
    obtain ⟨s,hs,hstep⟩ := actual_chase_step K U N r (by omega)
     (c-actualTotalD K U N b) hcy hep hpre
    refine ⟨b+s,?_,?_⟩
    · exact ((actualTotalE K U (N+1)).map_add b s).trans
       ((congrArg₂ (fun x y => x+y) hb hs).trans (add_zero _))
    · have hres : c-actualTotalD K U N (b+s) =
       (c-actualTotalD K U N b)-actualTotalD K U N s := by
        rw [(actualTotalD K U N).map_add]
        abel
      exact Eq.mp (congrArg (fun z => actualLowerZero K U N z (r+1)) hres.symm) hstep
 obtain ⟨b,hb,hpre⟩ := hh (N+1) le_rfl
 refine ⟨b,hb,?_⟩
 have hz : c-actualTotalD K U N b=0 := by
  funext a
  exact hpre a (by have ha := a.property; omega)
 exact (sub_eq_zero.mp hz).symm
#print axioms actual_finite_kernel_filling
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
