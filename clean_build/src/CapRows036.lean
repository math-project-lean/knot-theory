import ChartVolume036
import OutgoingMassRead
import RetainedMassRead
import AddedWeight
import OutgoingWindow
import NeckPieces
import PhysicalSlots
import ClosedTargetValues
import FlatClosedTargetValues036
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import CapGapOutside
import JetGap
import GlobalTargetBack
import IncomingScatter
import OutgoingScatter
import PostedDualRead
import SlotSymbol
import CutBySlots
import RawProjection
import ActualRegular036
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
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "rho" => DeckPhysicalMeasure.density D.atlas D.metric
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

def sRows (i : D.atlas.Chart) (s : D.SourceCore) (z : E) : Fibre :=
  rootDensity D i z • sFrame D i z (s.val i z)
def tRows (i : D.atlas.Chart) (t : D.TargetCore) (z : E) : Fibre :=
  rootDensity D i z • tFrame D i z (Knot036.Cutoff.observe D i z t)

theorem sRows_norm (i : D.atlas.Chart) (s : D.SourceCore) (z : E) (hz : z ∈ U i) :
    ‖sRows D i s z‖ ^ 2 = (rho) i z * sourceEnergy D 0 s (D.atlas.projection i z) := by
  rw [sRows,root_norm D i z hz,source_energy D i s z hz]

theorem tRows_norm (h : positiveStar D) (i : D.atlas.Chart) (t : D.TargetCore)
    (z : E) (hz : z ∈ U i) :
    ‖tRows D i t z‖ ^ 2 = (rho) i z * targetEnergy D 0 t (D.atlas.projection i z) := by
  rw [tRows,root_norm D i z hz,target_energy D h i t z hz]

theorem tObserve_smooth (i : D.atlas.Chart) (t : D.TargetCore) :
    ContDiffOn ℝ ∞ (fun z => Knot036.Cutoff.observe D i z t) (U i) := by
  have hZero : ContDiffOn ℝ ∞ (fun z : E => t.1.val i z Fin.elim0) (U i) := by
    have h := (continuousMultilinearCurryFin0 ℝ E (D.colour i)).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth t.1 i)
    apply h.congr
    intro z _
    exact congrArg (fun v : Fin 0 → E => t.1.val i z v) (Subsingleton.elim _ 0)
  exact hZero.prodMk (NativeCompactCore.core_smooth t.2.val i)

theorem sRows_smooth (i : D.atlas.Chart) (s : D.SourceCore) :
    ContDiffOn ℝ ∞ (sRows D i s) (U i) :=
  (root_smooth D i).smul ((smooth_frames D i).1.clm_apply (NativeCompactCore.core_smooth s i))

theorem tRows_smooth (i : D.atlas.Chart) (t : D.TargetCore) :
    ContDiffOn ℝ ∞ (tRows D i t) (U i) :=
  (root_smooth D i).smul ((smooth_frames D i).2.2.1.clm_apply (tObserve_smooth D i t))

theorem sRows_linear (i : D.atlas.Chart) (s t : D.SourceCore) (c : ℝ) (z : E) :
    sRows D i (s+c • t) z = sRows D i s z + c • sRows D i t z := by
  change rootDensity D i z • sFrame D i z (s.val i z + c • t.val i z) = _
  rw [map_add,map_smul,smul_add,smul_comm (rootDensity D i z) c]
  rfl
theorem tRows_linear (i : D.atlas.Chart) (s t : D.TargetCore) (c : ℝ) (z : E) :
    tRows D i (s+c • t) z = tRows D i s z + c • tRows D i t z := by
  unfold tRows
  rw [map_add,map_smul,map_add,map_smul,smul_add,smul_comm (rootDensity D i z) c]

theorem sRows_slice (hm : chartVolume D) (i : D.atlas.Chart) :
    ∃ R, restrictionLaw D (sourceInsertionLinear D 0) (sRows D) i R :=
  restrict_frame D hm (sourceInsertionLinear D 0) (sRows D) (sourceEnergy D 0)
    (sourceInsertion_denseRange D 0) (sRows_linear D) (sRows_smooth D)
    (sourceEnergy_integrable D 0) (source_norm_sq_integral D 0) (sRows_norm D) i

theorem tRows_slice (hm : chartVolume D) (h : positiveStar D) (i : D.atlas.Chart) :
    ∃ R, restrictionLaw D (targetInsertionLinear D 0) (tRows D) i R := by
  k036_bind (restrict_frame D hm (targetInsertionLinear D 0) (tRows D) (targetEnergy D 0)) from_slots
    [P043NativeChannelCores.targetInsertion_denseRange D 0,tRows_linear D,tRows_smooth D,
      targetEnergy_integrable D 0,target_norm_sq_integral D 0,tRows_norm D h,i]

#print axioms sRows
#print axioms tRows
#print axioms sRows_norm
#print axioms tRows_norm
#print axioms tObserve_smooth
#print axioms sRows_smooth
#print axioms tRows_smooth
#print axioms sRows_linear
#print axioms tRows_linear
#print axioms sRows_slice
#print axioms tRows_slice
end Knot036.Tail
end
