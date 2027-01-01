import AD05_T_1059.ActualColumnPrefixV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
def actualTotalCycle (N : ℕ) (c : actualTotal K U N) : Prop :=
 ((actualTotalChain K U).d N (N-1)).hom c = 0
def actualLowerZero (N : ℕ) (c : actualTotal K U N) (r : ℕ) : Prop :=
 ∀ a : actualDiagonal N, a.val.1 < r → c a = 0
theorem actual_positive_column_horizontal_cycle (p q : ℕ) (c : actualTotal K U (p+q+1))
 (hc : actualTotalCycle K U (p+q+1) c)
 (hl : c (⟨(p,q+1),by omega⟩ : actualDiagonal (p+q+1)) = 0) :
 (actualHorizontalBoundary K U (p+1) q).hom
  (c (⟨(p+1,q),by omega⟩ : actualDiagonal (p+q+1))) = 0 := by
 have hc' : ((actualTotalChain K U).d (p+q+1) (p+q)).hom c = 0 := by
  have heq : p+q+1-1=p+q := by omega
  unfold actualTotalCycle at hc
  rw [heq] at hc
  exact hc
 have hd := ConcreteCategory.congr_hom (actual_total_chain_d K U (p+q)) c
 have hD : actualTotalD K U (p+q) c = 0 := hd.symm.trans hc'
 have he := congrArg (fun y : actualTotal K U (p+q) => y (⟨(p,q),rfl⟩ : actualDiagonal (p+q))) hD
 let x := c (⟨(p+1,q),by omega⟩ : actualDiagonal (p+q+1))
 let y := c (⟨(p,q+1),by omega⟩ : actualDiagonal (p+q+1))
 let b := (actualHorizontalBoundary K U (p+1) q).hom
 let v := (actualVertical K U (p+1) (q+1) q).hom
 change b x + ((-1 : ℤ)^p) • v y = 0 at he
 have hy : y = 0 := hl
 have hv : v y = 0 := (congrArg v hy).trans v.map_zero
 have ht : ((-1 : ℤ)^p) • v y = 0 :=
  (congrArg (fun t : actualOrderedRow K U (p+1) q => ((-1 : ℤ)^p) • t) hv).trans (smul_zero _)
 exact ((congrArg (fun t => b x + t) ht).trans (add_zero _)).symm.trans he
#print axioms actualTotalCycle
#print axioms actualLowerZero
#print axioms actual_positive_column_horizontal_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
