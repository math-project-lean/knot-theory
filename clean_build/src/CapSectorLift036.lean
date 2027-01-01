import CapRetract036
import SectorLift036
import SigmaCap036
import CapColour036
import ChannelLaws036
import SmoothEnds036
import SilentPhysicalNatural036
import NaturalFrame036
import ReadTangent036
import AreaDomain036
import ChartOrtho036
import SilentSourceParallel036
import FlatActualModelRow036
import FilledPeriods036
import CompactSector036
import FilledExact036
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


open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SC01 Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceActualCapInteriorModel
open SourceCapBoundaryIdentification SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
universe u v w
local notation "eu" => 𝓘(ℝ,Plane)
local notation "hc" => modelWithCornersEuclideanHalfSpace 4
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "n₀" => (p+1:ℕ)
local notation "h₀" => (Nat.succ_pos p)
local notation "NM" => ↥(capInteriorOpen x d n₀ h₀)
local notation "NF" => CapFilledCarrier x d n₀
local notation "incl" => (Subtype.val : NM → NF)
local notation "incl_s" => capInterior_inclusion_smooth x d n₀ h₀
local notation "ρm" => capFilledPositiveDeck x d n₀
local notation "ρo" => capInteriorPositiveDeckHomeomorph x d n₀ h₀

local instance : ChartedSpace (EuclideanHalfSpace 4) NF := capFilledChartedSpace x d n₀ h₀
local instance : IsManifold hc ∞ NF := capFilledIsManifold x d n₀ h₀
local instance : T2Space NF := SourceCapFilledHausdorff.capFilled_t2Space x d n₀
local instance : CompactSpace NF := SourceCapFilledCompact.capFilled_compactSpace x d n₀ h₀
local instance : ChartedSpace Plane NM := capInteriorEuclideanChartedSpace x d n₀ h₀
local instance : IsManifold (eu) ∞ NM := capInteriorEuclideanIsManifold x d n₀ h₀

open Knot036.Membrane SC36P035
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261114 ActualCapFilledPositiveDeckPeriod074
local notation "iback" => nativeSmoothPullback hc (eu) (incl_s)
local notation "odeck" => nativeSmoothPullback (eu) (eu)
  (capInteriorPositiveDeck_contMDiff x d n₀ h₀)
local notation "fdeck" => SC22Deck.positiveFilledPullback x d n₀ h₀
local notation "PF" => OmegaF x d n₀ h₀
local notation "PO" => OmegaO x d n₀ h₀
local notation "dF" => dFilled x d n₀ h₀
local notation "UM" => _root_.Knot036.Membrane.primitive_one

theorem cap_sector {k : ℕ} (z : ℂ) (hz : z ^ n₀ = 1)
    (a : NForm NM k) (ha : dForm a = 0) (he : odeck k a = z • a)
    (K : Set NM) (hK : IsCompact K) :
    ∃ b : PF k, dF k b = 0 ∧ fdeck k b = z • b ∧
      ∀ q ∈ K, (iback k b).val q = a.val q := by
  have h := Knot036.Tail.lift_sector incl (incl_s) (retract_cap x d p)
    ρm (ρo) (capFilledPositiveDeck_smooth x d n₀ h₀)
    (capInteriorPositiveDeck_contMDiff x d n₀ h₀)
    rfl n₀ h₀ (capFilledPositiveDeck_iterate_period x d n₀) z hz a ha he K hK
  k036_done h

def cap_retain (k : ℕ) : NForm NM k →ₗ[ℂ] ↥(PO k) := toRetainedOrdinary x d n₀ h₀ k

theorem cap_retain_apply (k : ℕ) (a : NForm NM k) :
    (cap_retain x d p k a).val = a.val := rfl

theorem cap_retain_restrict (k : ℕ) (b : PF k) :
    cap_retain x d p k (iback k b) = filledInteriorRestriction x d n₀ h₀ k b := rfl

def cap_native (k : ℕ) : ↥(PO k) →ₗ[ℂ] NForm NM k := by
  apply LinearMap.codRestrict _ (PO k).subtype
  intro a
  change a.val ∈ ordinaryNativeSubmodule x d n₀ h₀ k
  rw [ordinaryNativeSubmodule_eq]
  exact a.property

theorem cap_native_apply (k : ℕ) (a : PO k) :
    (cap_native x d p k a).val = a.val := rfl

theorem exact_back {k : ℕ} (b : PF (k+1)) (a : NForm NM (k+1))
    (K : Set NM) (h : ∀ q ∈ K, (iback (k+1) b).val q = a.val q)
    (hu : ∃ u : PF k, dF k u = b) :
    ∃ u : NForm NM k, ∀ q ∈ K, (dForm u).val q = a.val q := by
  obtain ⟨u,rfl⟩ := hu
  refine ⟨iback k u,?_⟩
  intro q hq
  unfold dForm
  rw [← LinearMap.comp_apply, nativeD_pullback, LinearMap.comp_apply]
  exact h q hq

variable (raw : ASDSetup.Raw.{u} d.disk (p+1) x.omega)

include raw in
theorem exact_one_cap (a : NForm NM 1) (ha : dForm a = 0)
    (K : Set NM) (hK : IsCompact K) :
    ∃ u : NForm NM 0, ∀ q ∈ K, (dForm u).val q = a.val q := by
  obtain ⟨b,hb,h⟩ := lift_closed incl (incl_s) (retract_cap x d p) a ha K hK
  exact exact_back x d p b a K h (UM x d p raw b hb)

include raw in
theorem exact_fixed_cap (hp : 0 < p) (a : NForm NM 2) (ha : dForm a = 0)
    (he : odeck 2 a = a) (K : Set NM) (hK : IsCompact K) :
    ∃ u : NForm NM 1, ∀ q ∈ K, (dForm u).val q = a.val q := by
  obtain ⟨b,hb,hs,h⟩ := cap_sector x d p 1 (one_pow _) a ha
    (he.trans (one_smul _ a).symm) K hK
  rw [one_smul] at hs
  exact exact_back x d p b a K h
    (_root_.Knot036.Membrane.primitive_fixed x d p raw hp b hb hs)

#print axioms cap_sector
#print axioms cap_retain
#print axioms cap_retain_apply
#print axioms cap_retain_restrict
#print axioms cap_native
#print axioms cap_native_apply
#print axioms exact_back
#print axioms exact_one_cap
#print axioms exact_fixed_cap
end Knot036.Tail
end
