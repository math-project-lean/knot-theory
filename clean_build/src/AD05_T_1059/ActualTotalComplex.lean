import AD05_T_1059.ActualTotalSquareV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
def actualTotalChain : ChainComplex (ModuleCat ℚ) ℕ :=
 ChainComplex.of (fun n => ModuleCat.of ℚ (actualTotal K U n))
  (fun n => ModuleCat.ofHom (actualTotalD K U n))
  (fun n => congrArg ModuleCat.ofHom (actual_total_square K U n))
theorem actual_total_chain_d (n : ℕ) :
 (actualTotalChain K U).d (n+1) n = ModuleCat.ofHom (actualTotalD K U n) := by
 simp [actualTotalChain,ChainComplex.of]
theorem actual_total_chain_degree_zero (q : ℕ) : (actualTotalChain K U).d 0 q = 0 := by
 apply HomologicalComplex.shape
 simp
#print axioms actualTotalChain
#print axioms actual_total_chain_d
#print axioms actual_total_chain_degree_zero
#check ChainComplex.mkHom
#check HomologicalComplex.Hom.mk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
