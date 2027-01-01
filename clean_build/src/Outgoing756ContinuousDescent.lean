import Outgoing756LocalizedCutoff
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapProjectionMatchingNeighborhood
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod


theorem outgoing756_continuous_descent (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (F : CapFilledCarrier x d n → ℝ)
    (cf : Continuous F) (inv : ∀ q,F (capFilledPositiveDeck x d n q)=F q) :
    ∃ f : ClosedBall4 → ℝ,Continuous f ∧ ∀ q,f (capBranchedProjection x d n q)=F q := by
  classical
  let pi := capBranchedProjection x d n
  let sec := fun y=>Classical.choose (capBranchedProjection_surjective x d n y)
  have right (y) : pi (sec y)=y := Classical.choose_spec (capBranchedProjection_surjective x d n y)
  have iter (j : ℕ) (q) : F ((capFilledPositiveDeck x d n)^[j] q)=F q := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',inv,ih]
  let f := F ∘ sec
  have pull (q) : f (pi q)=F q := by
    obtain ⟨j,hj⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn (sec (pi q)) q).mp (right _)
    change F (sec (pi q))=F q
    rw [hj]
    exact iter j.val q
  refine ⟨f,?_,pull⟩
  apply (originalCapProjection_isQuotientMap x d n hn).continuous_iff.mpr
  have eq : f ∘ pi=F := funext pull
  change Continuous (f ∘ pi)
  rw [eq]
  exact cf
#print axioms outgoing756_continuous_descent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
