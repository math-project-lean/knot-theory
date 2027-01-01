import AD05_T_1059.ActualTotalAugmentedPointV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
def actualTotalToSmall : actualTotalChain K U ⟶ chains (smallSpecies K U) where
 f n := ModuleCat.ofHom (actualTotalE K U n)
 comm' i j h := by
  change j+1=i at h
  subst i
  rw [actual_total_chain_d]
  apply ConcreteCategory.hom_ext
  intro c
  exact (actual_total_augmentation_point K U j c).symm
#print axioms actualTotalToSmall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
