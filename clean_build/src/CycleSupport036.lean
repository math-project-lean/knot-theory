import TwoSupport036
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
import CapSectorLift036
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

local instance : ChartedSpace (EuclideanHalfSpace 4) NF := capFilledChartedSpace x d n₀ h₀
local instance : IsManifold hc ∞ NF := capFilledIsManifold x d n₀ h₀
local instance : T2Space NF := SourceCapFilledHausdorff.capFilled_t2Space x d n₀
local instance : CompactSpace NF := SourceCapFilledCompact.capFilled_compactSpace x d n₀ h₀
local instance : ChartedSpace Plane NM := capInteriorEuclideanChartedSpace x d n₀ h₀
local instance : IsManifold (eu) ∞ NM := capInteriorEuclideanIsManifold x d n₀ h₀

open Knot036.Membrane SC36P035
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261114 ActualCapFilledPositiveDeckPeriod074
local notation "odeck" => nativeSmoothPullback (eu) (eu)
  (capInteriorPositiveDeck_contMDiff x d n₀ h₀)

attribute [local implicit_reducible] SC01.OmegaC
local notation "Vc" => (fun k : ℕ => (OmegaC x d n₀ h₀ k : Type))
local instance : ∀ k, AddCommGroup (Vc k) := compactGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vc k) := compactModules x d n₀ h₀
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).module
local notation "C₀" => (Hc x d n₀ h₀ 2)
local notation "Zc" => Cycles (V:=Vc) (dCompact x d n₀ h₀) 2
local notation "Bc" => Boundaries (V:=Vc) (dCompact x d n₀ h₀) (dCompact_sq x d n₀ h₀) 2
local notation "α" => (Fin 2 → ℂ)
local notation "qc" => (show ↥(Zc) →ₗ[ℂ] C₀ from (Bc).mkQ)
local notation "Q₀" => (show C₀ →ₛₗ[starRingEnd ℂ] (C₀ →ₗ[ℂ] ℂ) from SC04.actualCompactQ x d n₀ h₀)
local notation "wedge" => SC04.compactWedge₄ x d n₀ h₀ 2
local notation "ccj" => SC04.mixedCompactConjForm x d n₀ h₀ 2
local notation "trace" => (actualSC02 x d n₀ h₀).Tplus
local notation "scale" => SC04.originalMixedScale n₀
local notation "ret" => cap_retain x d p 2
local notation "nat" => cap_native x d p 2

local instance (k : ℕ) : AddCommGroup (Hc x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (Hc x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance

def open_cycle : ↥(Zc) →ₗ[ℂ] NForm NM 2 :=
  (nat).comp ((OmegaC x d n₀ h₀ 2).subtype.comp (Zc).subtype)

theorem read_cycle (c : ↥(Zc)) :
    (open_cycle x d p c).val = c.val.val.val := rfl

theorem cycle_support (g : α →ₗ[ℂ] ↥(Zc)) :
    ∃ K : Set NM, IsCompact K ∧ ∀ v (q : NM), (g v).val.val.val q ≠ 0 → q ∈ K := by
  let a := (NativeSmooth (M:=NM) (eu) 2).subtype.comp ((open_cycle x d p).comp g)
  exact uniform_two_support a (fun v => (g v).val.property)

theorem q_read (c : ↥(Zc)) :
    Q₀ (qc c) (qc c) =
    scale * trace (wedge (ccj c.val) (ret (open_cycle x d p c))) := by
  k036_done SC04.actualCompactQ_representatives x d n₀ h₀ c c

#print axioms open_cycle
#print axioms read_cycle
#print axioms cycle_support
#print axioms q_read
end Knot036.Tail
end
