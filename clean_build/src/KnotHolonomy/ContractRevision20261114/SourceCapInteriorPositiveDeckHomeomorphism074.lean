import KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel

/-!
SOURCE-FIRST / UNBUILT. Three finite heads preserving the LITERAL actual
capInteriorOpen=interiorOpen(H4), with SAME original charted structure,
open-subspace topology and positive generator. No replacement definition
as a ball-projection preimage is used or assumed.

The axis is fixed pointwise. At every cover point, original chartAt is
the ACTUAL capFilledCoverChart centered at that very cover point. Its
proved projection readback is the original ball chart centered at the
same projected point, evaluated at that projected point. Positive deck
projection equality therefore gives equality of ENTIRE actual chartAt
self-coordinates, not an inference from projection equality alone.

By the original definition I.IsInteriorPoint z means
I(chartAt z z) belongs to interior(range I). This explicit coordinate
equality proves the actual interior iff. The whole-cap homeomorphism is
then restricted to that SAME literal open subtype, with both inverse
membership and continuity proved internally. No wanted interior/map
invariance is supplied as a hypothesis, no new cap/metric/operator/Raw.

All original x/d/n>0 and every axis/offaxis point are retained; original
SOURCE+1/fullquantifiers/SAME remain. This is not yet the finite ZMod
action, Hc complex representation, eta-character sector, flatframe/LS/PD
or fullA8. Positive deck versus inverse-pullback convention stays separate.
Lean/import/guard/probe/PC/network/download/transfer/spawn0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074

open Set Function Topology Manifold
open scoped Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace
open SourceCapCoverChartReadback SourceActualCapInteriorModel
open SourceCapFilledPositiveDeckHomeomorphism074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- ENTIRE original chartAt self-coordinate equality: actual cover chart
readback off axis and literal fixed points on axis. -/
theorem capFilledPositiveDeck_chartAt_self (n : ℕ) (hn : 0 < n)
    (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    chartAt (EuclideanHalfSpace 4) (capFilledPositiveDeck x d n z) (capFilledPositiveDeck x d n z) =
      chartAt (EuclideanHalfSpace 4) z z := by
  letI := capFilledChartedSpace x d n hn
  cases z with
  | inl e =>
      change capFilledCoverChart x d n (capPositiveDeck x d n e)
          (capCoverInclusion x d n (capPositiveDeck x d n e)) =
        capFilledCoverChart x d n e (capCoverInclusion x d n e)
      rw [capFilledCoverChart_projection_value x d n (capPositiveDeck x d n e)
            (capCoverInclusion x d n (capPositiveDeck x d n e))
            (capFilledCoverChart_mem_source x d n (capPositiveDeck x d n e)),
          capFilledCoverChart_projection_value x d n e (capCoverInclusion x d n e)
            (capFilledCoverChart_mem_source x d n e)]
      change chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n (capPositiveDeck x d n e))
          (capCoverBallProjection x d n (capPositiveDeck x d n e)) =
        chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e) (capCoverBallProjection x d n e)
      have hp : capCoverBallProjection x d n (capPositiveDeck x d n e) =
          capCoverBallProjection x d n e :=
        congrArg (fun q : SourceCapComplement x d => q.val) (capPositiveDeck_projection x d n e)
      rw [hp]
  | inr p => rfl

/-- Genuine invariance of the literal ORIGINAL manifold interiorOpen(H4).
It is proved from actual chart coordinates, not a projection-based retag. -/
theorem capFilledPositiveDeck_mem_interior_iff (n : ℕ) (hn : 0 < n)
    (z : CapFilledCarrier x d n) :
    capFilledPositiveDeck x d n z ∈ capInteriorOpen x d n hn ↔
      z ∈ capInteriorOpen x d n hn := by
  letI := capFilledChartedSpace x d n hn
  change (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) (capFilledPositiveDeck x d n z)
        (capFilledPositiveDeck x d n z)) ∈ interior (range (𝓡∂ 4)) ↔
    (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) z z) ∈ interior (range (𝓡∂ 4))
  rw [capFilledPositiveDeck_chartAt_self x d n hn z]

/-- SAME positive full generator restricted to the SAME literal open
interior, with its unchanged subtype topology. No invariant-subset premise. -/
def capInteriorPositiveDeckHomeomorph (n : ℕ) (hn : 0 < n) :
    capInteriorOpen x d n hn ≃ₜ capInteriorOpen x d n hn := by
  let U := capInteriorOpen x d n hn
  let h := capFilledPositiveDeckHomeomorph x d n hn
  have hmem (z : CapFilledCarrier x d n) : h z ∈ U ↔ z ∈ U := by
    change capFilledPositiveDeck x d n z ∈ capInteriorOpen x d n hn ↔
      z ∈ capInteriorOpen x d n hn
    exact capFilledPositiveDeck_mem_interior_iff x d n hn z
  exact
    { toFun := fun z => ⟨h z, (hmem z).2 z.property⟩
      invFun := fun z => ⟨h.symm z, (hmem (h.symm z)).1 (by
        rw [h.apply_symm_apply]
        exact z.property)⟩
      left_inv := fun z => Subtype.ext (h.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (h.apply_symm_apply z.val)
      continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

end KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
