import P037OutgoingMeasureClosure
import ExitCharts036
import P053RefinedSignedCore
import P053E29OriginalOutgoingPhysicalMetric
import MetricPost036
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


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort
open P037Postings
open Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (m₀ : ℕ)
  (S : ASDSetup.Raw.{u} d.disk (m₀+1) x.omega) 
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d (m₀+1) S (Nat.succ_pos m₀) anchor)
local notation "NN" => ActualIncomingNativeCap x d
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)
local notation "π₁" => physicalProjection x d (m₀+1)
local notation "π₂" => outgoingNativeToPhysical x d (m₀+1) (Nat.succ_pos m₀)
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d (m₀+1) (Nat.succ_pos m₀) S anchor B
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d (m₀+1) (Nat.succ_pos m₀) S hS
local notation "μ₂" => actualGG40NativeSeamMeasure x d (m₀+1) (Nat.succ_pos m₀) S anchor B
local notation "nu₁" => Measure.map (π₁) ((↑(m₀+1) : ENNReal)⁻¹ • (μ₁))
local notation "nu₂" => Measure.map (π₂) ((↑(m₀+1) : ENNReal)⁻¹ • (μ₂))
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) :=
  outgoingNativeAuxiliary_hausdorff x d (m₀+1) (Nat.succ_pos m₀)
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "g₂" => P043OutgoingPhysical.metric x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "A₂" => P043OutgoingPhysical.atlas x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "CS" => P037OutgoingCalibration.actualCharts x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "CV" => P037OutgoingAtlas.charts_cover x d (m₀+1) (Nat.succ_pos m₀) S anchor B
local notation "gRaw" => P037OutgoingMetric.nativeMetric x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor (Nat.succ_pos m₀) B
local notation "oc" => P043OutgoingPhysical.oldCharts x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "D₂" => P043OutgoingPhysical.coverData x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "a0" => P043OutgoingPhysical.base_zero x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "a1" => P043OutgoingPhysical.base_add x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "ad" => P043OutgoingPhysical.base_orbit_type x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS

local notation "yu" => 𝓘(ℝ,Plane)
local notation "Mρ" => fun (i : sel) (z : Plane) => density4 ((g₂).tensor i z)
local notation "rawI" => (↥(nativeAuxCapInterior x d (m₀+1)) ⊕ (OutgoingChartIndex x d (m₀+1) (Nat.succ_pos m₀) × ℝ))
local notation "rawD" => fun (i : rawI) (z : Plane) => density4 ((gRaw).tensor i z)
local notation "σ" => P037OutgoingCalibration.coordinateSign x d (m₀+1) (Nat.succ_pos m₀)
local notation "cali" => P037OutgoingCalibration.calibration x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS

open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "JC" => assembleCap x d (m₀+1) S hS hAb anchor
local notation "deck₀" => deck x d (m₀+1) S hS hAb pos anchor
local notation "actC" => signedTransport x d S hS hAb anchor (deck₀)
local notation "χ₁" => fun k : ZMod (m₀+1) => zeta x ^ k.val
local notation "χ₀" => fun _ : ZMod (m₀+1) => (1 : ℂ)

local notation "Q₁" => root_read x d (m₀+1) S hS anchor hAb
local notation "Q₀" => axis_read x d (m₀+1) S hS anchor hAb
local notation "col" => root_column x d (m₀+1) S hS anchor hAb
local notation "Cout" => P043OutgoingPhysical.channel x d (m₀+1) (Nat.succ_pos m₀) S hS hAb anchor B (deck₀) 0 (-0)
local notation "Cin" => P043IncomingPhysicalChannel.channel x d (m₀+1) (Nat.succ_pos m₀) S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d (m₀+1) (Nat.succ_pos m₀) S anchor B t (-t)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS t (-t)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)
local notation "Γ₂" => P026LC.nativeLC (A₂) (g₂)

open NativePositiveWeights

local notation "B₂" => P043OutgoingPhysical.coefficientLaws x d (m₀+1) (Nat.succ_pos m₀) S hS hAb anchor B (deck₀) 0 (-0)
local notation "H₂" => fun p : OO => height (Cout) (W₂) (π₂ p)

local notation "r₂" => actualOutgoingNativeEndHeight x d (m₀+1) (Nat.succ_pos m₀)

local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d (m₀+1) (Nat.succ_pos m₀)) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d (m₀+1) (Nat.succ_pos m₀)

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

local notation "eₒ" => end_post x d m₀ S hS anchor B
local notation "by₂" => outgoingBoundaryChartedSpace x d (m₀+1) (Nat.succ_pos m₀)

open P037AuxiliaryGlobalMetric P037MetricGluing P037GlobalMetric P037OrientedCharts
open P037OrientedGeometry P043QuotientAtlasAllRefinement

theorem exit_straight :
    letI := c₂; letI := smoothO; letI := by₂
    straight_end (nc) (R₂) (eₒ) := by
  letI := c₂
  letI := smoothO
  letI := by₂
  letI := outgoingBoundary_smoothAtlas x d (m₀+1) (Nat.succ_pos m₀)
  let G := outgoingTensor x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS
  let g := outgoingBoundaryMetric x d (m₀+1) (Nat.succ_pos m₀) B.g
  refine ⟨G,g,?_,?_⟩
  · intro j z hz l k
    let i := j.1.1
    let L := (signEquiv (m:=4) j.1.2).symm.toContinuousLinearMap
    let c := (CS) i
    have hd : (L z) ∈ c.target := by
      have hq := P043QuotientAtlasAllRefinement.charts_target_subset (yu) (oc) (F) (a0) (a1) (ad) j hz
      have ho := ((oc) j.1).toPartialEquiv.map_target hq
      change ((oc) j.1).symm z ∈ (P037OrientedGeometry.charts (yu) (CS) (cali) j.1).source at ho
      rw [P037OrientedGeometry.charts,refinedChart_source] at ho
      obtain ⟨p,hp,he⟩ := ho
      have hy : (oc) j.1 p.val = z := by
        rw [he]
        exact ((oc) j.1).toPartialEquiv.right_inv hq
      have ht := c.toPartialEquiv.map_source p.property
      have hL : L z = c p := by
        rw [← hy]
        exact (signEquiv (m:=4) j.1.2).symm_apply_apply _
      rwa [hL]
    have hf : vel (yu) (yu) ((nc) j).symm z = (vel (yu) (yu) c.symm (L z)).comp L := by
      have hh := vel_comp (yu) (yu) (yu)
        (c.symm.mdifferentiableAt (by simp) hd) (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt)
      rw [vel_space,L.hasFDerivAt.fderiv] at hh
      exact hh
    rw [hf,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    let v := frameVector ((R₂) j z) l
    let w := frameVector ((R₂) j z) k
    have he : G (c.symm (L z)) (vel (yu) (yu) c.symm (L z) (L v))
        (vel (yu) (yu) c.symm (L z) (L w)) =
        (gRaw).tensor i (L z) (L v) (L w) :=
      tangentTensor_chart (yu) (CS) (CV) (gRaw) i (L z) hd (L v) (L w)
    exact he.trans ((P043OutgoingPhysical.metric_original_all_slots x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS j z v w).symm.trans
      (onFrame_metric _ _ ((g₂).symmetric j) ((g₂).positive j) z hz l k))
  · exact real_post_metric (U:=gg40SignedTailTime B.gamma) (neg_lt_zero.mpr B.gamma_pos)
      (outgoingTailPosting x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS)
      G g (outgoingTailPosting_source x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS)
      (outgoing_tail_readback x d (m₀+1) (Nat.succ_pos m₀) S anchor B hS)

#print axioms exit_straight
end Knot036.Tail
end
