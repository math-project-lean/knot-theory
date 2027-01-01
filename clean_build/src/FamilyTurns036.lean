import IncomingRotation036
import OutgoingRotation036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Registry809 Geometry.GG02.NormalizedFamily809
open SourceActualTwoCapGluing001
universe u v

section
variable {M : Type v} [TopologicalSpace M]

def wellTurned (L : Native949ChartData M) : Prop :=
  ∀ k : ZMod L.order, k ≠ 0 → EqOn (L.deck k) (turnBy L.order k) L.domain

theorem wellTurned.trivial (L : Native949ChartData M) (hl : L.order = 1) :
    wellTurned L := by
  intro k hk
  have he : ∀ N : ℕ, N = 1 → ∀ l : ZMod N, l = 0 := by
    rintro _ rfl l
    exact Subsingleton.elim _ _
  exact False.elim (hk (he _ hl k))

theorem wellTurned.shrink (L : Native949ChartData M) (h : wellTurned L)
    (V : Set M) (hv : IsOpen V) (a : ℝ) :
    wellTurned ((L.overOriginalOpen V hv).reframe (Reentry983.retained950NativeGauge a).symm) := by
  intro k hk y hy
  let G := Reentry983.retained950NativeGauge a
  have hz : G.symm y ∈ L.domain := hy.1
  change G (L.deck k (G.symm y)) = turnBy L.order k y
  rw [h k hk hz]
  exact reframe_rotation _ _ _ (turn_matrix L.order k) a y
end

variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem all_outgoing (q : ↥(actual962FullPiece x d n)) :
    wellTurned (actual966ChartAt x d n S hn q) := by
  rcases q with ⟨q,hq⟩
  rcases q with e|p
  · apply wellTurned.trivial
    rfl
  · intro k _
    exact outgoing_rotation x d n hn p ⟨Sum.inr p,hq⟩ rfl k

theorem family_turns (β : ℝ) (i : Normalized809Index x d n S) :
    wellTurned (normalized809Family x d n S hn β i) := by
  rcases i with q|q
  · apply wellTurned.shrink
    exact all_outgoing x d n hn S q
  rcases q with q|q
  · intro k _ y _
    have hEq :
        (SourceActualIncomingMetricDeck001.incomingMetricRotationIsometry
          (deckCircle n (k.val:ℤ))).toLinearIsometry.toContinuousLinearMap = turnBy n k :=
      planeMatrix_injective ((incoming_rotation _).trans (retained_rotation n (k.val:ℤ)).symm)
    exact DFunLike.congr_fun hEq y
  rcases q with q|q
  · apply wellTurned.shrink
    intro k _ y _
    rfl
  · apply wellTurned.trivial
    rfl

#print axioms wellTurned
#print axioms wellTurned.trivial
#print axioms wellTurned.shrink
#print axioms all_outgoing
#print axioms family_turns
end Knot036.Chart
end
