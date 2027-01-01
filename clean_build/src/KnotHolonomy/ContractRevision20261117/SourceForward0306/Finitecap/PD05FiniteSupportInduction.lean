import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SupportMVGluing
import Mathlib.Algebra.Category.ModuleCat.Biproducts
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X : Type} [TopologicalSpace X]

theorem supportAbove_union (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : ℕ)
    (k : Subsingleton (supportH n K)) (l : Subsingleton (supportH n L))
    (ov : Subsingleton (supportH (n+1) (K ∩ L))) :
    Subsingleton (supportH n (K ∪ L)) := by
  letI := k
  letI := l
  let e := (ModuleCat.biprodIsoProd (supportH n K) (supportH n L)).toLinearEquiv
  have inj := (ModuleCat.mono_iff_injective (nativeHomologyT n K L)).mp
    (actualSupportHomologyT_mono_of_overlap_zero K L hK hL n ov)
  exact ⟨fun a b => inj (e.injective (Subsingleton.elim _ _))⟩

/-- A finite certified covering recursion. Its leaves are supplied by true
local chart support results. Each branch uses a separate (possibly empty)
description of the actual overlap; it does not pretend overlaps are charts. -/
inductive FiniteSupportFold (d : ℕ) (ori : ∀ p : X, supportH d ({p} : Set X)) : Set X → Prop
  | leaf (K : Set X) (h : IsClosed K)
      (vanish : ∀ n, d < n → Subsingleton (supportH n K))
      (restrict : allPointRestrictionInjective d K)
      (positive : ∃ a : supportH d K, positiveReadback d ori a) : FiniteSupportFold d ori K
  | join (K L : Set X)
      (left : FiniteSupportFold d ori K) (right : FiniteSupportFold d ori L)
      (overlap : FiniteSupportFold d ori (K ∩ L)) : FiniteSupportFold d ori (K ∪ L)

theorem finiteSupportFold_checked (d : ℕ) (ori : ∀ p : X, supportH d ({p} : Set X))
    {K : Set X} (h : FiniteSupportFold d ori K) :
    IsClosed K ∧ (∀ n, d < n → Subsingleton (supportH n K)) ∧
      allPointRestrictionInjective d K ∧ (∃! a : supportH d K, positiveReadback d ori a) := by
  induction h with
  | leaf K h van inj p =>
    obtain ⟨a,ha⟩ := p
    exact ⟨h,van,inj,a,ha,fun _ hb => inj _ _ (fun x => (hb x).trans (ha x).symm)⟩
  | join K L _ _ _ ihK ihL ihO =>
    obtain ⟨hK,vK,iK,pK⟩ := ihK
    obtain ⟨hL,vL,iL,pL⟩ := ihL
    obtain ⟨_,vO,iO,_⟩ := ihO
    have ov := vO (d+1) (Nat.lt_succ_self d)
    have Q := allPointRestrictionInjective_union K L hK hL d ov iK iL
    obtain ⟨a,ha,_⟩ := pK
    obtain ⟨b,hb,_⟩ := pL
    have agree := positiveReadback_agree_on_intersection d ori K L iO ha hb
    obtain ⟨c,⟨hcK,hcL⟩,_⟩ := native_support_glue K L hK hL d ov a b agree
    have hc := glued_positiveReadback d ori K L ha hb hcK hcL
    exact ⟨hK.union hL,fun n hn =>
      supportAbove_union K L hK hL n (vK n hn) (vL n hn) (vO (n+1) (Nat.lt_trans hn (Nat.lt_succ_self n))),
      Q,c,hc,fun _ he => Q _ _ (fun p => (he p).trans (hc p).symm)⟩

#print axioms supportAbove_union
#print axioms finiteSupportFold_checked
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
