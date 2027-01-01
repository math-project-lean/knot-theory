import AD05_T_1059.ActualCycleResidualV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)
theorem actual_chase_step (N r : ℕ) (hr : r≤N) (c : actualTotal K U N)
 (hc : actualTotalCycle K U N c) (he : actualTotalE K U N c=0)
 (hl : actualLowerZero K U N c r) :
 ∃ b : actualTotal K U (N+1), actualTotalE K U (N+1) b=0 ∧
  actualLowerZero K U N (c-actualTotalD K U N b) (r+1) := by
 let a : actualDiagonal N := ⟨(r,N-r),by omega⟩
 have ha : (actualHorizontalBoundary K U r (N-r)).hom (c a)=0 :=
  actual_first_column_horizontal_cycle K U N c hc he a hl
 let x := (actualHorizontalHomotopy K U (r+1) (N-r)).hom (c a)
 let b := actualSingleColumn K U N a x
 refine ⟨b,actual_single_column_augmentation K U N a x,?_⟩
 intro t ht
 by_cases hlow : t.val.1 < r
 · have hc0 := hl t hlow
   have hd0 : actualTotalD K U N b t = 0 :=
    actual_single_column_lower K U N r (N-r) t.val.1 t.val.2 a.property t.property hlow x
   exact (congrArg₂ (fun y z => y-z) hc0 hd0).trans (sub_self _)
 · have hta : t=a := actual_diagonal_eq_first t a (by change t.val.1=r; omega)
   subst t
   have hd : actualTotalD K U N b a = c a := actual_single_cycle_fills K U N a (c a) ha
   exact (congrArg (fun z => c a-z) hd).trans (sub_self _)
#print axioms actual_chase_step
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
