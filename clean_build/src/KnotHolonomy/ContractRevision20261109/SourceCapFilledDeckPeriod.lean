import KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckSmooth

/-! The same positive deck is actually n-periodic: its original cyclic
fibre coordinate increases by +1. This supplies the smooth inverse as an
iterate, including the branch axis and the half-space boundary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckPeriod
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceActualCapPositiveDeck
open SourceActualCapSlitDeck SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

theorem capCyclicFiberCoordinate_injective (y : SourceCapComplement x d) :
    Injective (capCyclicFiberCoordinate x d n y) := by
  intro a b h
  apply (capCyclicFiberEquiv x d n y).symm.injective
  exact h

theorem capPositiveDeckFiber_iterate_coordinate (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) (m : ℕ) :
    capCyclicFiberCoordinate x d n y ((capPositiveDeckFiber x d n y)^[m] e)=
      capCyclicFiberCoordinate x d n y e+(m : ZMod n) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply',capPositiveDeckFiber_coordinate,ih]
      simp only [Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one,add_assoc]

theorem capPositiveDeckFiber_iterate_period (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    (capPositiveDeckFiber x d n y)^[n] e=e := by
  apply capCyclicFiberCoordinate_injective x d n y
  rw [capPositiveDeckFiber_iterate_coordinate]
  simp

theorem capPositiveDeckFiber_iterate_val (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) (m : ℕ) :
    ((capPositiveDeckFiber x d n y)^[m] e).val=(capPositiveDeck x d n)^[m] e.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change capPositiveDeck x d n (((capPositiveDeckFiber x d n y)^[m] e).val)=_
      rw [ih]

theorem capPositiveDeck_iterate_period (e : CapCyclicComplementCover x d n) :
    (capPositiveDeck x d n)^[n] e=e := by
  let a : capCyclicCoverProjection x d n ⁻¹' {capCyclicCoverProjection x d n e} := ⟨e,rfl⟩
  have h := congrArg Subtype.val (capPositiveDeckFiber_iterate_period x d n _ a)
  rw [capPositiveDeckFiber_iterate_val] at h
  exact h

theorem capFilledPositiveDeck_iterate_cover (e : CapCyclicComplementCover x d n) (m : ℕ) :
    (capFilledPositiveDeck x d n)^[m] (capCoverInclusion x d n e)=
      capCoverInclusion x d n ((capPositiveDeck x d n)^[m] e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      rfl

theorem capFilledPositiveDeck_iterate_axis (p : CapSurface x) (m : ℕ) :
    (capFilledPositiveDeck x d n)^[m] (capBranchInclusion x d n p)=capBranchInclusion x d n p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,capFilledPositiveDeck_axis]

theorem capFilledPositiveDeck_iterate_period (z : CapFilledCarrier x d n) :
    (capFilledPositiveDeck x d n)^[n] z=z := by
  cases z with
  | inl e =>
      change (capFilledPositiveDeck x d n)^[n] (capCoverInclusion x d n e)=_
      rw [capFilledPositiveDeck_iterate_cover,capPositiveDeck_iterate_period]
      rfl
  | inr p => exact capFilledPositiveDeck_iterate_axis x d n p n

theorem capFilledPositiveDeck_iterate_smooth (hn : 0<n) (m : ℕ) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ((capFilledPositiveDeck x d n)^[m]) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  induction m with
  | zero => exact contMDiff_id
  | succ m ih =>
      apply ((capFilledPositiveDeck_smooth x d n hn).comp ih).congr
      intro z
      exact Function.iterate_succ_apply' (capFilledPositiveDeck x d n) m z

def capFilledPositiveDeckDiffeomorph (hn : 0<n) :
    letI := capFilledChartedSpace x d n hn
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (CapFilledCarrier x d n) (CapFilledCarrier x d n) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hn1 : n-1+1=n := Nat.sub_add_cancel hn
  exact
    { toEquiv :=
        { toFun := capFilledPositiveDeck x d n
          invFun := (capFilledPositiveDeck x d n)^[n-1]
          left_inv := fun z => (Function.iterate_succ_apply (capFilledPositiveDeck x d n) (n-1) z).symm.trans
            (by rw [Nat.succ_eq_add_one,hn1]; exact capFilledPositiveDeck_iterate_period x d n z)
          right_inv := fun z => (Function.iterate_succ_apply' (capFilledPositiveDeck x d n) (n-1) z).symm.trans
            (by rw [Nat.succ_eq_add_one,hn1]; exact capFilledPositiveDeck_iterate_period x d n z) }
      contMDiff_toFun := capFilledPositiveDeck_smooth x d n hn
      contMDiff_invFun := capFilledPositiveDeck_iterate_smooth x d n hn (n-1) }

theorem capFilledPositiveDeckDiffeomorph_apply (hn : 0<n) (z : CapFilledCarrier x d n) :
    capFilledPositiveDeckDiffeomorph x d n hn z=capFilledPositiveDeck x d n z := rfl

#print axioms capFilledPositiveDeck_iterate_period
#print axioms capFilledPositiveDeckDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckPeriod
