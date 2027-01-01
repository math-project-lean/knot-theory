import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceActualCapPositiveDeck SourceActualCapSlitDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalCapCover_sameFiber_orbit (hn : 0<n) (e f : CapCyclicComplementCover x d n)
    (h : capCyclicCoverProjection x d n e=capCyclicCoverProjection x d n f) :
    ∃ j : Fin n,e=(capPositiveDeck x d n)^[j.val] f := by
  letI : NeZero n := ⟨hn.ne'⟩
  let y := capCyclicCoverProjection x d n f
  let a : capCyclicCoverProjection x d n ⁻¹' {y} := ⟨e,h⟩
  let b : capCyclicCoverProjection x d n ⁻¹' {y} := ⟨f,rfl⟩
  let z := capCyclicFiberCoordinate x d n y a-capCyclicFiberCoordinate x d n y b
  let j : Fin n := ⟨z.val,ZMod.val_lt z⟩
  have q : (capPositiveDeckFiber x d n y)^[j.val] b=a := by
    apply capCyclicFiberCoordinate_injective x d n y
    rw [capPositiveDeckFiber_iterate_coordinate]
    change capCyclicFiberCoordinate x d n y b+(z.val : ZMod n)=capCyclicFiberCoordinate x d n y a
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    abel
  refine ⟨j,?_⟩
  have v := congrArg Subtype.val q
  rw [capPositiveDeckFiber_iterate_val] at v
  exact v.symm

theorem originalFullCapProjection_iterate (a : CapFilledCarrier x d n) (j : ℕ) :
    capBranchedProjection x d n ((capFilledPositiveDeck x d n)^[j] a)=capBranchedProjection x d n a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',capFilledPositiveDeck_projection,ih]
#print axioms originalCapCover_sameFiber_orbit
#print axioms originalFullCapProjection_iterate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
