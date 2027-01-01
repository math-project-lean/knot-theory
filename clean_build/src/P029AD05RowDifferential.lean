import P029AD05LeadingColumn

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological

theorem diagonalH_injective (N : ℕ) : Function.Injective (@actualDiagonalH N) := by
  intro a b h
  apply Subtype.ext
  have hp := congrArg (fun z => z.val.1) h
  have hq := congrArg (fun z => z.val.2) h
  change a.val.1+1=b.val.1+1 at hp
  change a.val.2=b.val.2 at hq
  exact Prod.ext (Nat.add_right_cancel hp) hq

variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
variable (A : Type) [CommRing A] (E : ModuleCat ℚ)
variable [Module A E] [SMulCommClass ℚ A E]

/-- At a cell with positive horizontal and vertical degrees, the native
dual differential is literally the alternating face sum plus signed local
vertical differential. Both predecessors remain on their original diagonals. -/
theorem native_row_mixed (N : ℕ) (r : TotalRowCochains K U E (N+1))
    (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=ι) (a.val.1+2)) :
    totalRowCochainEquiv K U A E ((N+1)+1)
      ((actualTotalChain K U).d ((N+1)+1) (N+1) ≫
        (totalRowCochainEquiv K U A E (N+1)).symm r)
      (actualDiagonalH (actualDiagonalV a)) l =
    (∑ j : Fin (a.val.1+2), ((-1 : ℤ)^j.val) •
      ((SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f (a.val.2+1) ≫
        r (actualDiagonalV a) (actualDeleteLabel l j))) +
    ((-1 : ℤ)^(a.val.1+1)) •
      ((chains (actualIntersectionSpecies K U l)).d (a.val.2+1) a.val.2 ≫
        r (actualDiagonalH a) l) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let c : actualTotal K U ((N+1)+1) := Pi.single (actualDiagonalH (actualDiagonalV a))
    ((Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (a.val.1+2) =>
      (chains (actualIntersectionSpecies K U e)).X (a.val.2+1)) l).hom z)
  change ((actualTotalChain K U).d ((N+1)+1) (N+1) ≫
    (totalRowCochainEquiv K U A E (N+1)).symm r).hom c = _
  rw [total_coboundary_formula]
  have hh : (∑ b : actualDiagonal (N+1), (Sigma.desc (r b)).hom
      ((actualHorizontalBoundary K U (b.val.1+1) b.val.2).hom (c (actualDiagonalH b)))) =
    (Sigma.desc (r (actualDiagonalV a))).hom
      ((actualHorizontalBoundary K U (a.val.1+1) (a.val.2+1)).hom
        ((Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (a.val.1+2) =>
          (chains (actualIntersectionSpecies K U e)).X (a.val.2+1)) l).hom z)) := by
    rw [Finset.sum_eq_single (actualDiagonalV a)]
    · dsimp only [c]
      rw [Pi.single_eq_same]
      rfl
    · intro b hb hba
      have he : actualDiagonalH b ≠ actualDiagonalH (actualDiagonalV a) :=
        fun h => hba (diagonalH_injective (N+1) h)
      dsimp only [c]
      rw [Pi.single_eq_of_ne he, map_zero, map_zero]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  have hv : (∑ b : actualDiagonal (N+1), ((-1 : ℤ)^b.val.1) • (Sigma.desc (r b)).hom
      ((actualVertical K U (b.val.1+1) (b.val.2+1) b.val.2).hom (c (actualDiagonalV b)))) =
    ((-1 : ℤ)^(a.val.1+1)) • (Sigma.desc (r (actualDiagonalH a))).hom
      ((actualVertical K U (a.val.1+2) (a.val.2+1) a.val.2).hom
        ((Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (a.val.1+2) =>
          (chains (actualIntersectionSpecies K U e)).X (a.val.2+1)) l).hom z)) := by
    rw [Finset.sum_eq_single (actualDiagonalH a)]
    · dsimp only [c]
      change ((-1 : ℤ)^(a.val.1+1)) • (Sigma.desc (r (actualDiagonalH a))).hom
        ((actualVertical K U (a.val.1+2) (a.val.2+1) a.val.2).hom
          ((Pi.single (actualDiagonalH (actualDiagonalV a)) _ : actualTotal K U ((N+1)+1))
            (actualDiagonalH (actualDiagonalV a)))) = _
      rw [Pi.single_eq_same]
    · intro b hb hba
      have he : actualDiagonalV b ≠ actualDiagonalH (actualDiagonalV a) := by
        intro h
        apply hba
        apply diagonalV_injective (N+1)
        exact h
      dsimp only [c]
      rw [Pi.single_eq_of_ne he, map_zero, map_zero, smul_zero]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  rw [hh,hv]
  have hh' := row_horizontal K U A E a.val.1 (a.val.2+1)
    (Sigma.desc (r (actualDiagonalV a))) l
  have hv' := row_vertical K U A E (a.val.1+1) (a.val.2+1) a.val.2
    (Sigma.desc (r (actualDiagonalH a))) l
  simp only [rowCochainEquiv_apply, Sigma.ι_comp_desc] at hh' hv'
  exact congrArg₂ (fun u v : E => u+v)
    (ConcreteCategory.congr_hom hh' z)
    (congrArg (fun w : E => ((-1 : ℤ)^(a.val.1+1)) • w)
      (ConcreteCategory.congr_hom hv' z))

/-- The vertical-degree-zero row has exactly the alternating horizontal
face contribution, with no nonexistent negative-degree vertical term. -/
theorem native_row_horizontal_zero (N : ℕ) (r : TotalRowCochains K U E N)
    (a : actualDiagonal N) (hq : a.val.2=0)
    (l : actualOrderedLabels (ι:=ι) (a.val.1+2)) :
    totalRowCochainEquiv K U A E (N+1)
      ((actualTotalChain K U).d (N+1) N ≫
        (totalRowCochainEquiv K U A E N).symm r) (actualDiagonalH a) l =
    ∑ j : Fin (a.val.1+2), ((-1 : ℤ)^j.val) •
      ((SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f a.val.2 ≫
        r a (actualDeleteLabel l j)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let c : actualTotal K U (N+1) := Pi.single (actualDiagonalH a)
    ((Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (a.val.1+2) =>
      (chains (actualIntersectionSpecies K U e)).X a.val.2) l).hom z)
  change ((actualTotalChain K U).d (N+1) N ≫
    (totalRowCochainEquiv K U A E N).symm r).hom c = _
  rw [total_coboundary_formula]
  have hv : (∑ b : actualDiagonal N, ((-1 : ℤ)^b.val.1) • (Sigma.desc (r b)).hom
      ((actualVertical K U (b.val.1+1) (b.val.2+1) b.val.2).hom (c (actualDiagonalV b)))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have he : actualDiagonalV b ≠ actualDiagonalH a := by
      intro h
      have h' := congrArg (fun t => t.val.2) h
      change b.val.2+1=a.val.2 at h'
      omega
    dsimp only [c]
    rw [Pi.single_eq_of_ne he, map_zero, map_zero, smul_zero]
  rw [hv, add_zero, Finset.sum_eq_single a]
  · dsimp only [c]
    rw [Pi.single_eq_same]
    have hh := row_horizontal K U A E a.val.1 a.val.2 (Sigma.desc (r a)) l
    simp only [rowCochainEquiv_apply, Sigma.ι_comp_desc] at hh
    exact ConcreteCategory.congr_hom hh z
  · intro b hb hba
    have he : actualDiagonalH b ≠ actualDiagonalH a :=
      fun h => hba (diagonalH_injective N h)
    dsimp only [c]
    rw [Pi.single_eq_of_ne he, map_zero, map_zero]
  · intro ha
    exact False.elim (ha (Finset.mem_univ _))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
