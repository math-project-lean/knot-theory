import FastBound
import LocalPair
import Outgoing809Interior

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


theorem axis_chart_read (p : CapSurface x) (w : CapFilledCarrier x d n)
    (hw : w ∈ (capFilledAxisChart x d n hn p).source) :
    ∃ a : CapFullChartDomain x d p, w = capFullChartMap x d n p a ∧
      (capFilledAxisChart x d n hn p) w = capFullModelEmbedding x d p a := by
  let e := capFilledTubeChart x d n hn p
  exact ⟨e.symm w, (e.right_inv hw.1).symm, rfl⟩

theorem outgoing_read (p : CapSurface x) (q : ↥(actual962FullPiece x d n))
    (hq : (q : CapFilledCarrier x d n) = Sum.inr p)
    (v : Plane) (hv : v ∈ (actual962Chart x d n hn q).source) :
    ∃ a : CapFullChartDomain x d p,
      (actual962Chart x d n hn q) v = capFullChartMap x d n p a ∧
      v = (capFullModelEmbedding x d p a).val := by
  letI : ChartedSpace E4 ↥(capInteriorOpen x d n hn) := capInteriorEuclideanChartedSpace x d n hn
  let r := actual962Interior x d n hn q
  let j := (Repair809.outgoing870ChartPartial x d n hn r).toOpenPartialHomeomorph
  let w := j.symm v
  have ht : v ∈ j.target := hv.1
  have hw : w ∈ j.source := j.map_target ht
  have h₁ : (actual962Chart x d n hn q) v = w.val := by rfl
  have h₂ : ((capFilledChartAt x d n hn q.val) w.val).val = v := by
    k036_done j.right_inv ht
  have h₃ : w.val ∈ (capFilledChartAt x d n hn q.val).source := by
    exact hw.1.1.2
  rw [hq] at h₂ h₃
  obtain ⟨a,ha,hb⟩ := axis_chart_read x d n hn p w.val h₃
  exact ⟨a,h₁.trans ha,h₂.symm.trans (congrArg Subtype.val hb)⟩

#print axioms axis_chart_read
#print axioms outgoing_read
end Knot036.Chart
end
