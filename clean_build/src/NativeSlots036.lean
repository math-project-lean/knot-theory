import SlotLaw036
import EntryCharts036
import FrameFactsCap036
import PostLaw036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "E" => D.atlas.Model
local notation "m" => D.atlas.dimension
local notation "U" i:arg => D.atlas.domain i

local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.Coh Knot036.Trivial Knot036.Gaussian P053.DeckConnection P026LC

theorem native_slot (h : capLaws D) (i : D.atlas.Chart) (z : E) (hz : z ∈ U i)
    (e : Fin m → E)
    (he : ∀ j, e j = actualTangentFrame D.metric i z j)
    (hg : ∀ j k, D.metric.tensor i z (e j) (e k) = if j = k then 1 else 0) :
    slot_law e (nativeLC D.atlas D.metric i z) (D.hodge.star i z)
      (fun s => outputAt D i s z) (tFrame D i z) z := by
  have hc : D.connection = silent D.atlas D.colour D.metric := h.2.2.2.2.2.2
  refine ⟨?_,?_,D.hodge.involution i z hz,slot_inner e _ _ ?_⟩
  · intro s
    change -metricTrace D.metric i z (orderedCovariantTensor D.connection i s z) = _
    rw [hc,← frameTrace_eq_metricTrace D.metric i z hz _ hg]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro j _
    have hv : (fun _ : Fin 2 => e j) = ![e j,e j] := by funext k; fin_cases k <;> rfl
    rw [← cov_flat (V:=D.colour) D.metric i s z (e j) (e j)]
    exact congrArg (orderedCovariantTensor (silent D.atlas D.colour D.metric) i s z) hv
  · intro s
    refine ⟨realAlternationLinear m 2 (D.colour i)
      (orderedCovariantTensor (silent D.atlas D.colour D.metric) i s z),
      alt_flat (V:=D.colour) D.metric i s z (native_torsion D.atlas D.metric i z hz),?_⟩
    unfold outputAt
    rw [hc]
    rfl
  · intro a ha
    rw [funext he]
    exact (tgtFour_norm D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
      (D.metric.positive i) (C₀ i) z hz (frame_oriented D.metric i z hz) a
      ((h.1 i z hz a.2).symm.trans ha)).1

theorem source_slot (i : D.atlas.Chart) (z : E) (hz : z ∈ U i)
    (e : Fin m → E)
    (he : ∀ j, e j = actualTangentFrame D.metric i z j)
    (a : S₁ i) :
    ‖sFrame D i z a‖ ^ 2 = ∑ j, ‖a ![e j]‖ ^ 2 := by
  rw [funext he]
  refine (srcFour_norm D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i) z hz a).trans ?_
  let b : (Fin 1 → Fin m) ≃ Fin m := Equiv.funUnique _ _
  refine Fintype.sum_equiv b _ _ (fun j => ?_)
  have he' : (fun k => actualTangentFrame D.metric i z (j k)) = ![actualTangentFrame D.metric i z (b j)] := by
    funext k
    fin_cases k
    rfl
  exact congrArg (fun w => ‖a w‖ ^ 2) he'

#print axioms native_slot
#print axioms source_slot
end Knot036.Tail
end
