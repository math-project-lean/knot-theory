import P009RelativeNaturality
import P009HomologyBridge

/-! The original signed AD05 total comparison.  The only intermediate input is
row quotient exactness, which is discharged by the certified original cells. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Total
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Relative

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y) (h : K ≤ L)

/-- Exactness of the quotient by the literal inclusion, in each positive label row. -/
def RowFilling : Prop := ∀ (p q : ℕ) (y : actualOrderedRow L U (p+1) q),
  (∃ a : actualOrderedRow K U (p+1) (q-1),
    (actualVertical L U (p+1) q (q-1)).hom y =
      (rowInclusion U h (p+1) (q-1)).hom a) →
  ∃ (x : actualOrderedRow K U (p+1) q)
    (b : actualOrderedRow L U (p+1) (q+1)),
    y = (rowInclusion U h (p+1) q).hom x +
      (actualVertical L U (p+1) (q+1) q).hom b

def RelativeCycle (N : ℕ) (c : actualTotal L U N) : Prop :=
  ∃ a : actualTotal K U (N-1),
    ((actualTotalChain L U).d N (N-1)).hom c =
      totalInclusionLinear U h (N-1) a

def AboveZero (N : ℕ) (c : actualTotal L U N) (r : ℕ) : Prop :=
  ∀ a : actualDiagonal N, r ≤ a.val.1 → c a = 0

theorem inclusion_injective (N : ℕ) :
    Function.Injective (totalInclusionLinear U h N) :=
  (ModuleCat.mono_iff_injective ((totalInclusion U h).f N)).mp inferInstance

theorem total_inclusion_comm (N : ℕ) (c : actualTotal K U N) :
    ((actualTotalChain L U).d N (N-1)).hom (totalInclusionLinear U h N c) =
      totalInclusionLinear U h (N-1) (((actualTotalChain K U).d N (N-1)).hom c) :=
  ConcreteCategory.congr_hom ((totalInclusion U h).comm N (N-1)) c

theorem total_boundary_cycle (N : ℕ) (b : actualTotal L U (N+1)) :
    ((actualTotalChain L U).d N (N-1)).hom (actualTotalD L U N b) = 0 := by
  have hh := ConcreteCategory.congr_hom
    ((actualTotalChain L U).d_comp_d (N+1) N (N-1)) b
  rw [actual_total_chain_d] at hh
  exact hh

theorem residual_relative_cycle (N : ℕ) (c : actualTotal L U N)
    (hc : RelativeCycle U h N c) (x : actualTotal K U N)
    (b : actualTotal L U (N+1)) :
    RelativeCycle U h N (c - totalInclusionLinear U h N x - actualTotalD L U N b) := by
  obtain ⟨a,ha⟩ := hc
  let dx : actualTotal K U (N-1) := ((actualTotalChain K U).d N (N-1)).hom x
  refine ⟨a - dx, ?_⟩
  dsimp only [dx]
  rw [map_sub, map_sub, ha, total_inclusion_comm, total_boundary_cycle, sub_zero, map_sub]

theorem vertical_zero_degree (p : ℕ) : actualVertical L U p 0 0 = 0 := by
  apply Sigma.hom_ext
  intro l
  simp only [actualVertical, Sigma.ι_comp_desc, comp_zero]
  rw [HomologicalComplex.shape _ 0 0 (by simp), zero_comp]

theorem top_row_relative_cycle_add (r q : ℕ)
    (c : actualTotal L U (r+q)) (hc : RelativeCycle U h (r+q) c)
    (hz : AboveZero U (r+q) c (r+1)) :
    ∃ a : actualOrderedRow K U (r+1) (q-1),
      (actualVertical L U (r+1) q (q-1)).hom (c ⟨(r,q),rfl⟩) =
      (rowInclusion U h (r+1) (q-1)).hom a := by
  cases q with
  | zero =>
    refine ⟨0,?_⟩
    rw [vertical_zero_degree]
    exact (map_zero _).symm
  | succ q =>
    let a : actualDiagonal (r+q) := ⟨(r,q),rfl⟩
    obtain ⟨z,hz'⟩ := hc
    have he := congrFun hz' a
    change ((actualTotalChain L U).d ((r+q)+1) (r+q)).hom c a =
      totalInclusionLinear U h (r+q) z a at he
    rw [actual_total_chain_d] at he
    have hH : c (actualDiagonalH a) = 0 := hz _ (by simp [a, actualDiagonalH])
    change (actualHorizontalBoundary L U (r+1) q).hom (c (actualDiagonalH a)) +
      ((-1 : ℤ)^r) • (actualVertical L U (r+1) (q+1) q).hom
        (c ⟨(r,q+1),rfl⟩) = (rowInclusion U h (r+1) q).hom (z a) at he
    rw [hH, map_zero, zero_add] at he
    refine ⟨((-1 : ℤ)^r) • z a, ?_⟩
    have hs : ((-1 : ℤ)^r) * ((-1 : ℤ)^r) = 1 := by
      rw [← mul_pow]; norm_num
    have he' := congrArg (fun v => ((-1 : ℤ)^r) • v) he
    change (actualVertical L U (r+1) (q+1) q).hom (c ⟨(r,q+1),rfl⟩) =
      (rowInclusion U h (r+1) q).hom (((-1 : ℤ)^r) • z a)
    simpa only [smul_smul, hs, one_smul, map_zsmul] using he'

theorem top_row_relative_cycle (N : ℕ) (a : actualDiagonal N)
    (c : actualTotal L U N) (hc : RelativeCycle U h N c)
    (hz : AboveZero U N c (a.val.1+1)) :
    ∃ x : actualOrderedRow K U (a.val.1+1) (a.val.2-1),
      (actualVertical L U (a.val.1+1) a.val.2 (a.val.2-1)).hom (c a) =
      (rowInclusion U h (a.val.1+1) (a.val.2-1)).hom x := by
  rcases a with ⟨⟨r,q⟩,ha⟩
  dsimp only [Prod.fst,Prod.snd] at ha
  subst N
  exact top_row_relative_cycle_add U h r q c hc hz

def verticalSingle (N : ℕ) (a : actualDiagonal N)
    (b : actualOrderedRow L U (a.val.1+1) (a.val.2+1)) : actualTotal L U (N+1) :=
  Pi.single (M:=fun z : actualDiagonal (N+1) => actualOrderedRow L U (z.val.1+1) z.val.2) (actualDiagonalV a) (((-1 : ℤ)^a.val.1) • b)

theorem verticalSingle_at (N : ℕ) (a : actualDiagonal N)
    (b : actualOrderedRow L U (a.val.1+1) (a.val.2+1)) :
    actualTotalD L U N (verticalSingle U N a b) a =
      (actualVertical L U (a.val.1+1) (a.val.2+1) a.val.2).hom b := by
  have hne : actualDiagonalH a ≠ actualDiagonalV a := by
    intro e
    have ee := congrArg (fun z : actualDiagonal (N+1) => z.val.1) e
    simp only [actualDiagonalH, actualDiagonalV] at ee
    omega
  have hs : ((-1 : ℤ)^a.val.1) * ((-1 : ℤ)^a.val.1) = 1 := by
    rw [← mul_pow]; norm_num
  change (actualHorizontalBoundary L U (a.val.1+1) a.val.2).hom
      (Pi.single (M:=fun z : actualDiagonal (N+1) => actualOrderedRow L U (z.val.1+1) z.val.2) (actualDiagonalV a) (((-1 : ℤ)^a.val.1) • b) (actualDiagonalH a)) +
    ((-1 : ℤ)^a.val.1) • (actualVertical L U (a.val.1+1) (a.val.2+1) a.val.2).hom
      (Pi.single (M:=fun z : actualDiagonal (N+1) => actualOrderedRow L U (z.val.1+1) z.val.2) (actualDiagonalV a) (((-1 : ℤ)^a.val.1) • b) (actualDiagonalV a)) = _
  rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, map_zero, zero_add,
    map_zsmul, smul_smul, hs, one_smul]

theorem verticalSingle_above (N : ℕ) (a t : actualDiagonal N)
    (ht : a.val.1 < t.val.1)
    (b : actualOrderedRow L U (a.val.1+1) (a.val.2+1)) :
    actualTotalD L U N (verticalSingle U N a b) t = 0 := by
  have hH : actualDiagonalH t ≠ actualDiagonalV a := by
    intro e
    have ee := congrArg (fun z : actualDiagonal (N+1) => z.val.1) e
    simp only [actualDiagonalH, actualDiagonalV] at ee
    omega
  have hV : actualDiagonalV t ≠ actualDiagonalV a := by
    intro e
    have ee := congrArg (fun z : actualDiagonal (N+1) => z.val.1) e
    simp only [actualDiagonalV] at ee
    omega
  change (actualHorizontalBoundary L U (t.val.1+1) t.val.2).hom
      (Pi.single (M:=fun z : actualDiagonal (N+1) => actualOrderedRow L U (z.val.1+1) z.val.2) (actualDiagonalV a) (((-1 : ℤ)^a.val.1) • b) (actualDiagonalH t)) +
    ((-1 : ℤ)^t.val.1) • (actualVertical L U (t.val.1+1) (t.val.2+1) t.val.2).hom
      (Pi.single (M:=fun z : actualDiagonal (N+1) => actualOrderedRow L U (z.val.1+1) z.val.2) (actualDiagonalV a) (((-1 : ℤ)^a.val.1) • b) (actualDiagonalV t)) = 0
  rw [Pi.single_eq_of_ne hH, Pi.single_eq_of_ne hV, map_zero, map_zero, smul_zero, add_zero]

theorem inclusion_single_at (N : ℕ) (a : actualDiagonal N)
    (x : actualOrderedRow K U (a.val.1+1) a.val.2) :
    totalInclusionLinear U h N (Pi.single a x) a =
      (rowInclusion U h (a.val.1+1) a.val.2).hom x := by
  change (rowInclusion U h (a.val.1+1) a.val.2).hom (Pi.single (M:=fun z : actualDiagonal N => actualOrderedRow K U (z.val.1+1) z.val.2) a x a) = _
  rw [Pi.single_eq_same]

theorem inclusion_single_ne (N : ℕ) (a t : actualDiagonal N) (ht : t ≠ a)
    (x : actualOrderedRow K U (a.val.1+1) a.val.2) :
    totalInclusionLinear U h N (Pi.single a x) t = 0 := by
  change (rowInclusion U h (t.val.1+1) t.val.2).hom (Pi.single (M:=fun z : actualDiagonal N => actualOrderedRow K U (z.val.1+1) z.val.2) a x t) = _
  rw [Pi.single_eq_of_ne ht, map_zero]

theorem total_relative_filling (hf : RowFilling U h) (N : ℕ)
    (c : actualTotal L U N) (hc : RelativeCycle U h N c) :
    ∃ (x : actualTotal K U N) (b : actualTotal L U (N+1)),
      c = totalInclusionLinear U h N x + actualTotalD L U N b := by
  have aux : ∀ r, r ≤ N+1 → ∀ c : actualTotal L U N,
      RelativeCycle U h N c → AboveZero U N c r →
      ∃ (x : actualTotal K U N) (b : actualTotal L U (N+1)),
        c = totalInclusionLinear U h N x + actualTotalD L U N b := by
    intro r
    induction r with
    | zero =>
      intro hr c hcy habove
      refine ⟨0,0,?_⟩
      rw [map_zero, map_zero, add_zero]
      funext a
      exact habove a (Nat.zero_le _)
    | succ r ih =>
      intro hr c hcy habove
      have hrN : r ≤ N := by omega
      let a : actualDiagonal N := ⟨(r,N-r),by omega⟩
      obtain ⟨x,b,hxb⟩ := hf r (N-r) (c a)
        (top_row_relative_cycle U h N a c hcy habove)
      let xs : actualTotal K U N := Pi.single a x
      let bs : actualTotal L U (N+1) := verticalSingle U N a b
      let c' := c - totalInclusionLinear U h N xs - actualTotalD L U N bs
      have hc' : RelativeCycle U h N c' := residual_relative_cycle U h N c hcy xs bs
      have hz' : AboveZero U N c' r := by
        intro t ht
        by_cases he : t=a
        · subst t
          change c a - totalInclusionLinear U h N (Pi.single a x) a -
            actualTotalD L U N (verticalSingle U N a b) a = 0
          rw [inclusion_single_at, verticalSingle_at, hxb]
          abel
        · have hp : r < t.val.1 := by
            by_contra hn
            apply he
            apply Subtype.ext
            apply Prod.ext
            · change t.val.1=r
              omega
            · have ht' := t.property
              change t.val.2=N-r
              omega
          change c t - totalInclusionLinear U h N (Pi.single a x) t -
            actualTotalD L U N (verticalSingle U N a b) t = 0
          rw [habove t (by omega), inclusion_single_ne U h N a t he,
            verticalSingle_above U N a t hp, sub_self, sub_self]
      obtain ⟨x',b',he⟩ := ih (by omega) c' hc' hz'
      refine ⟨xs+x',bs+b',?_⟩
      rw [map_add, map_add]
      change c - totalInclusionLinear U h N xs - actualTotalD L U N bs =
        totalInclusionLinear U h N x' + actualTotalD L U N b' at he
      calc
        c = (c - totalInclusionLinear U h N xs - actualTotalD L U N bs) +
            totalInclusionLinear U h N xs + actualTotalD L U N bs := by abel
        _ = _ := by rw [he]; abel
  exact aux (N+1) le_rfl c hc (by intro a ha; have hsum := a.property; omega)

theorem totalInclusion_quasiIso (hf : RowFilling U h) :
    QuasiIso (totalInclusion U h) := by
  apply P009Bridge.quasiIso_of_cycle_boundary_witnesses
  · intro N y hy
    obtain ⟨x,b,hxb⟩ := total_relative_filling U h hf N y ⟨0, by simpa using hy⟩
    refine ⟨x, ?_, b, ?_⟩
    · apply inclusion_injective U h (N-1)
      have hd := congrArg (((actualTotalChain L U).d N (N-1)).hom) hxb
      rw [map_add, total_inclusion_comm, total_boundary_cycle, add_zero, hy] at hd
      simpa using hd.symm
    · rw [actual_total_chain_d]
      apply sub_eq_iff_eq_add.mpr
      exact hxb.trans (add_comm _ _)
  · intro N x hx b hb
    have hbc : RelativeCycle U h (N+1) b := by
      refine ⟨x,?_⟩
      change ((actualTotalChain L U).d (N+1) N).hom b = totalInclusionLinear U h N x
      exact hb
    obtain ⟨a,c,hac⟩ := total_relative_filling U h hf (N+1) b hbc
    refine ⟨a,?_⟩
    apply inclusion_injective U h N
    have hd := congrArg (((actualTotalChain L U).d (N+1) N).hom) hac
    have hcomm : ((actualTotalChain L U).d (N+1) N).hom (totalInclusionLinear U h (N+1) a) =
        totalInclusionLinear U h N (((actualTotalChain K U).d (N+1) N).hom a) :=
      total_inclusion_comm U h (N+1) a
    have hz : ((actualTotalChain L U).d (N+1) N).hom (actualTotalD L U (N+1) c) = 0 :=
      total_boundary_cycle (L:=L) U (N+1) c
    rw [map_add, hcomm, hz, add_zero, hb] at hd
    exact hd.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Total
