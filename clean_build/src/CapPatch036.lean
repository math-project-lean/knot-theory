import PatchContract036
import NativeSlots036
import PlusPhysical036
import UnitDensity036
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
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram P026LC

theorem cap_patch (h : capLaws D) (i : D.atlas.Chart) :
    patch_contract D.dimension_four (U i) (D.metric.tensor i)
      (D.metric.symmetric i) (D.metric.positive i)
      (nativeLC D.atlas D.metric i) (D.hodge.star i) (outputAt D i) (tFrame D i) := by
  exact realize_patch D.dimension_four (U i) (D.metric.tensor i)
    (D.metric.symmetric i) (D.metric.positive i)
    (nativeLC D.atlas D.metric i) (D.hodge.star i) (outputAt D i) (tFrame D i)
    (D.atlas.domain_open i) (D.metric.smooth i) (nativeLC_smooth _ _ _)
    (native_torsion _ _ _) (native_metric _ _ _) (unit_smooth D i)
    (frame_oriented D.metric i) (h.1 i) (native_slot D h i)

#print axioms cap_patch
end Knot036.Tail
end
