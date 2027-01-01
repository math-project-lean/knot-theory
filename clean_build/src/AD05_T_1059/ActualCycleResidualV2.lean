import AD05_T_1059.ActualFirstColumnV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_total_boundary_cycle (N : ℕ) (b : actualTotal K U (N+1)) :
 actualTotalCycle K U N (actualTotalD K U N b) := by
 have hd := congrArg (fun f : (actualTotalChain K U).X (N+1) ⟶ (actualTotalChain K U).X N =>
  f ≫ (actualTotalChain K U).d N (N-1)) (actual_total_chain_d K U N)
 have hs := HomologicalComplex.d_comp_d (actualTotalChain K U) (N+1) N (N-1)
 exact ConcreteCategory.congr_hom (hd.symm.trans hs) b
theorem actual_total_cycle_sub_boundary (N : ℕ) (c : actualTotal K U N)
 (b : actualTotal K U (N+1)) (hc : actualTotalCycle K U N c) :
 actualTotalCycle K U N (c-actualTotalD K U N b) := by
 let d := ((actualTotalChain K U).d N (N-1)).hom
 have hb : d (actualTotalD K U N b) = 0 := actual_total_boundary_cycle K U N b
 exact (d.map_sub c (actualTotalD K U N b)).trans
  ((congrArg₂ (fun x y => x-y) hc hb).trans (sub_self _))
theorem actual_total_epsilon_sub_boundary (N : ℕ) (c : actualTotal K U N)
 (b : actualTotal K U (N+1)) (hc : actualTotalE K U N c=0)
 (hb : actualTotalE K U (N+1) b=0) :
 actualTotalE K U N (c-actualTotalD K U N b)=0 := by
 have hDb : actualTotalE K U N (actualTotalD K U N b)=0 :=
  (actual_total_augmentation_point K U N b).trans
   ((congrArg ((chains (smallSpecies K U)).d (N+1) N).hom hb).trans
    ((chains (smallSpecies K U)).d (N+1) N).hom.map_zero)
 exact ((actualTotalE K U N).map_sub c (actualTotalD K U N b)).trans
  ((congrArg₂ (fun x y => x-y) hc hDb).trans (sub_self _))
#print axioms actual_total_boundary_cycle
#print axioms actual_total_cycle_sub_boundary
#print axioms actual_total_epsilon_sub_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
