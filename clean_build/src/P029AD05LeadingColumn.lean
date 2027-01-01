import P029AD05DualRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological

theorem diagonalV_injective (N : ℕ) : Function.Injective (@actualDiagonalV N) := by
  intro a b h
  apply Subtype.ext
  have hp := congrArg (fun z => z.val.1) h
  have hq := congrArg (fun z => z.val.2) h
  change a.val.1=b.val.1 at hp
  change a.val.2+1=b.val.2+1 at hq
  exact Prod.ext hp (Nat.add_right_cancel hq)

variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
variable (A : Type) [CommRing A] (E : ModuleCat ℚ)
variable [Module A E] [SMulCommClass ℚ A E]

theorem row_desc_zero (p q : ℕ) :
    Sigma.desc (0 : RowCochains K U E p q) = 0 := by
  apply Sigma.hom_ext
  intro l
  simp only [Sigma.ι_comp_desc, Pi.zero_apply, comp_zero]

/-- At the first nonvanishing column, the exact native AD05 coboundary is
the original signed vertical differential. The horizontal terms vanish
because they read only strictly lower columns. -/
theorem native_leading_vertical (N : ℕ) (r : TotalRowCochains K U E N)
    (a : actualDiagonal N)
    (hlow : ∀ b : actualDiagonal N, b.val.1 < a.val.1 → r b = 0)
    (l : actualOrderedLabels (ι:=ι) (a.val.1+1)) :
    totalRowCochainEquiv K U A E (N+1)
      ((actualTotalChain K U).d (N+1) N ≫
        (totalRowCochainEquiv K U A E N).symm r) (actualDiagonalV a) l =
      ((-1 : ℤ)^a.val.1) •
        ((chains (actualIntersectionSpecies K U l)).d (a.val.2+1) a.val.2 ≫ r a l) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let c : actualTotal K U (N+1) := Pi.single (actualDiagonalV a)
    ((Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (a.val.1+1) =>
      (chains (actualIntersectionSpecies K U e)).X (a.val.2+1)) l).hom z)
  change ((actualTotalChain K U).d (N+1) N ≫
    (totalRowCochainEquiv K U A E N).symm r).hom c = _
  rw [total_coboundary_formula]
  have hh : (∑ b : actualDiagonal N, (Sigma.desc (r b)).hom
      ((actualHorizontalBoundary K U (b.val.1+1) b.val.2).hom
        (c (actualDiagonalH b)))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    by_cases he : actualDiagonalH b = actualDiagonalV a
    · have hp := congrArg (fun t => t.val.1) he
      change b.val.1+1=a.val.1 at hp
      rw [hlow b (by omega), row_desc_zero K U E]
      rfl
    · dsimp only [c]
      rw [Pi.single_eq_of_ne he, map_zero, map_zero]
  rw [hh, zero_add]
  rw [Finset.sum_eq_single a]
  · dsimp only [c]
    rw [Pi.single_eq_same]
    have hv := row_vertical K U A E a.val.1 (a.val.2+1) a.val.2 (Sigma.desc (r a)) l
    simp only [rowCochainEquiv_apply, Sigma.ι_comp_desc] at hv
    exact congrArg (fun w : E => ((-1 : ℤ)^a.val.1) • w)
      (ConcreteCategory.congr_hom hv z)
  · intro b hb hba
    have hv : actualDiagonalV b ≠ actualDiagonalV a :=
      fun h => hba (diagonalV_injective N h)
    dsimp only [c]
    rw [Pi.single_eq_of_ne hv, map_zero, map_zero, smul_zero]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- The degree-zero cell in the first nonvanishing column has no vertical
predecessor, while every possible horizontal predecessor is lower. -/
theorem native_leading_zero (N : ℕ) (r : TotalRowCochains K U E N)
    (b : actualDiagonal (N+1)) (hq : b.val.2=0)
    (hlow : ∀ a : actualDiagonal N, a.val.1 < b.val.1 → r a = 0)
    (l : actualOrderedLabels (ι:=ι) (b.val.1+1)) :
    totalRowCochainEquiv K U A E (N+1)
      ((actualTotalChain K U).d (N+1) N ≫
        (totalRowCochainEquiv K U A E N).symm r) b l = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let c : actualTotal K U (N+1) := Pi.single b
    ((Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (b.val.1+1) =>
      (chains (actualIntersectionSpecies K U e)).X b.val.2) l).hom z)
  change ((actualTotalChain K U).d (N+1) N ≫
    (totalRowCochainEquiv K U A E N).symm r).hom c = 0
  rw [total_coboundary_formula]
  have hh : (∑ a : actualDiagonal N, (Sigma.desc (r a)).hom
      ((actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom
        (c (actualDiagonalH a)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    by_cases he : actualDiagonalH a = b
    · have hp := congrArg (fun t => t.val.1) he
      change a.val.1+1=b.val.1 at hp
      rw [hlow a (by omega), row_desc_zero K U E]
      rfl
    · dsimp only [c]
      rw [Pi.single_eq_of_ne he, map_zero, map_zero]
  have hv : (∑ a : actualDiagonal N, ((-1 : ℤ)^a.val.1) • (Sigma.desc (r a)).hom
      ((actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom
        (c (actualDiagonalV a)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have he : actualDiagonalV a ≠ b := by
      intro h
      have h' := congrArg (fun t => t.val.2) h
      change a.val.2+1=b.val.2 at h'
      omega
    dsimp only [c]
    rw [Pi.single_eq_of_ne he, map_zero, map_zero, smul_zero]
  rw [hh,hv,zero_add]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
