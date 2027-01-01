import TailEntry
import ReverseCore
import ChartGradient
import NaturalLine
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9600
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Outgoing

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff SourceCapFilledChartedSpace
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource P043RotationPartialCopy NativeFiniteJets
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential P036OriginalTargetDensity
open P043ChannelMeasureTransport Knot036.Cutoff KnotHolonomy.P043OriginalWeight
local notation "B" => w.B
local notation "Col"  => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C₀" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fZ" => P043RotationPhysicalCutoff.fOutgoing x d n S hn anchor B
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) J C D F i j
local notation "QCap" q => P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor B D26 q
local notation "QCyl" q => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor B D26 q

local notation "Ix" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS
local notation "Jx" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "ZChart" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "τ[" i "," j "]" => cylinderToCap[i.1,j.1]

local notation "φ[" i "," j "]" => (⇑(cylinderToCap[i.1,j.1]))
local notation "πZ" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "πN" => outgoingNativeToPhysical x d n hn

local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) true
local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ZU" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ωZ" => (ZU).weight
local notation "ωN" => (NU).weight
local notation "PZ" => (ZU).atlas.projection
local notation "PN" => (NU).atlas.projection
local notation "fc" => fCylinder x d n S hn anchor B true


theorem outgoing_point_proj : letI := CS; ∀ (i : Ix) (j : Jx) (z : E4),
    z ∈ (τ[i,j]).source →
    PN i (φ[i,j] z) = πN (F ((D j.1).symm z)) := by
  letI := CS
  intro i j z hz
  let p := (F) ((D j.1).symm z)
  have hi : p ∈ (C i.1).source := hz.2.2
  have he : (C i.1).symm ((τ[i,j]) z) = p := (C i.1).left_inv hi
  k036_done congrArg (πN) he

include hphi in
theorem outgoing_point_weight : letI := CS; ∀ (i : Ix) (j : Jx) (z : E4),
    z ∈ (τ[i,j]).source → fc (PZ j z) ≠ 0 →
    (ωZ).val (PZ j z) = (ωN).val (PN i (φ[i,j] z)) := by
  letI := CS
  intro i j z hz hf
  let p := (D j.1).symm z
  have hp := outgoing_f_physical x d n S hn anchor B p
  have ha : (fZ) p ≠ 0 := by
    rw [hp]
    k036_done hf
  have hb := P043WeightedCapCylinderMatching.Outgoing.active x d n hn S hS hAb anchor B D26
    hphi (-(δ)) p ha
  have hc := outgoing_point_proj x d n hn S hS hAb anchor w D26 i j z hz
  have hd := congrArg (ωN).val hc
  k036_done hb.symm.trans hd.symm

theorem outgoing_point_smooth (j : Jx) (z : E4) (hz : z ∈ (ZChart j).target) :
    DifferentiableAt ℝ (fun y => fc (PZ j y)) z := by
  let M := (ZChart j).symm
  have hf := ((outgoing_f_smooth x d n S hn anchor B hS).comp_contMDiffOn M.contMDiffOn_toFun).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun a => fc (πZ (M a))) (ZChart j).target := hf.congr
    (fun a _ => (outgoing_f_physical x d n S hn anchor B (M a)).symm)
  k036_done (hg.contDiffAt ((ZChart j).open_target.mem_nhds hz)).differentiableAt (by simp)

#print axioms outgoing_point_proj
#print axioms outgoing_point_weight
#print axioms outgoing_point_smooth
end Knot036.Back.Outgoing
end
