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
set_option maxRecDepth 9600
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationNativeCoordinates NativeFiniteJets
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential P036OriginalTargetDensity
open P043ChannelMeasureTransport Knot036.Cutoff KnotHolonomy.P043OriginalWeight
local notation "B" => w.B
local notation "Col"  => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037IncomingShort.chartedSpace x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => P037IncomingGeometry.radialDiffeomorph x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "fZ" => P043RotationPhysicalCutoff.fIncoming x d n S hn anchor B
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor B D26
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) SphereTimeModel C D F i j


local notation "Ix" => (P037IncomingOriented.nativeAtlas x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le).Chart
local notation "Jx" => P043IncomingCylinderAtlas.ChartIndex
local notation "ZChart" => P043IncomingCylinderAtlas.charts n
local notation "τ[" i "," j "]" => cylinderToCap[i,j.1]
local notation "φ[" i "," j "]" => (fun z : E4 => localToGlobal (𝓡 4) C L i (cylinderToCap[i,j.1] z))
local notation "πZ" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "πN" => physicalProjection x d n

local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) false
local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ωZ" => (ZU).weight
local notation "ωN" => (NU).weight
local notation "PZ" => (ZU).atlas.projection
local notation "PN" => (NU).atlas.projection
local notation "fc" => fCylinder x d n S hn anchor B false


theorem incoming_point_proj : letI := CS; ∀ (i : Ix) (j : Jx) (z : E4),
    z ∈ (τ[i,j]).source →
    PN () (φ[i,j] z) = πN (F ((D j.1).symm z)) := by
  letI := CS
  intro i j z hz
  let p := (F) ((D j.1).symm z)
  have hi : p ∈ (C i).source := hz.2.2
  have he : (C i).symm ((τ[i,j]) z) = p := (C i).left_inv hi
  have hp := P043IncomingPhysicalAtlas.projection_original x d n ((C i).symm ((τ[i,j]) z))
  k036_done hp.trans (congrArg (πN) he)

include hphi in
theorem incoming_point_weight : letI := CS; ∀ (i : Ix) (j : Jx) (z : E4),
    z ∈ (τ[i,j]).source → fc (PZ j z) ≠ 0 →
    (ωZ).val (PZ j z) = (ωN).val (PN () (φ[i,j] z)) := by
  letI := CS
  intro i j z hz hf
  let p := (D j.1).symm z
  have hp := incoming_f_physical x d n S hn anchor B p
  have ha : (fZ) p ≠ 0 := by
    rw [hp]
    k036_done hf
  have hb := P043WeightedCapCylinderMatching.Incoming.active x d n hn S hS hAb anchor B D26
    hphi (-(δ)) p ha
  have hc := incoming_point_proj x d n hn S hS hAb anchor w D26 i j z hz
  have hd := congrArg (ωN).val hc
  k036_done hb.symm.trans hd.symm

theorem incoming_point_smooth (j : Jx) (z : E4) (hz : z ∈ (ZChart j).target) :
    DifferentiableAt ℝ (fun y => fc (PZ j y)) z := by
  let M := (ZChart j).symm
  have hf := ((incoming_f_smooth x d n S hn anchor B).comp_contMDiffOn M.contMDiffOn_toFun).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun a => fc (πZ (M a))) (ZChart j).target := hf.congr
    (fun a _ => (incoming_f_physical x d n S hn anchor B (M a)).symm)
  k036_done (hg.contDiffAt ((ZChart j).open_target.mem_nhds hz)).differentiableAt (by simp)

#print axioms incoming_point_proj
#print axioms incoming_point_weight
#print axioms incoming_point_smooth
end Knot036.Back.Incoming
end
