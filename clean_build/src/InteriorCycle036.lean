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
local notation "incl_s" => capInterior_inclusion_smooth x d n₀ h₀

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
local notation "dF" => dFilled x d n₀ h₀

attribute [local implicit_reducible] SC01.OmegaC
local notation "Vc" => (fun k : ℕ => (OmegaC x d n₀ h₀ k : Type))
local instance : ∀ k, AddCommGroup (Vc k) := compactGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vc k) := compactModules x d n₀ h₀
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).module
local notation "Zc" => Cycles (V:=Vc) (dCompact x d n₀ h₀) 2
local notation "cp" => compactPull x d p 2
local notation "Zr" => SC08.zeroExtendRelative x d n₀ h₀
local notation "Er" => SC08.supportedRestrictionEquiv x d n₀ h₀
local notation "wedge" => SC04.compactWedge₄ x d n₀ h₀ 2
local notation "ccj" => SC04.mixedCompactConjForm x d n₀ h₀ 2
local notation "trace" => (actualSC02 x d n₀ h₀).Tplus
local notation "scale" => SC04.originalMixedScale n₀
local notation "ret" => cap_retain x d p 2
local notation "nat" => cap_native x d p 2

def mixed_open (c : Vc 2) (a : NForm NM 2) : ℂ := scale * trace (wedge (ccj c) (ret a))

theorem mixed_open_eq (c : Vc 2) (a : NForm NM 2) (b : PF 2)
    (h : ∀ q : NM, c.val.val q ≠ 0 → (iback 2 b).val q = a.val q) :
    formMixed x d p c b = mixed_open x d p c a := by
  unfold formMixed mixed_open
  congr 2
  apply Subtype.ext
  apply Subtype.ext
  funext q
  change SC03.complexWedge₂₂ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap
      (c.val.val q)) ((iback 2 b).val q) =
    SC03.complexWedge₂₂ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap
      (c.val.val q)) (a.val q)
  by_cases hq : c.val.val q = 0
  · rw [hq]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [SC03.complexWedge₂₂_apply]
  rw [h q hq]

theorem relative_form (c : Vc 2) :
    iback 2 (Zr 2 c).val = nat c.val := by
  apply Subtype.ext
  have he := (Er 2).apply_symm_apply c
  k036_done congrArg (fun a : Vc 2 => a.val.val) he

theorem relative_closed (c : ↥(Zc)) :
    dF 2 (Zr 2 c.val).val = 0 := by
  have hcy : dCompact x d n₀ h₀ 2 c.val = 0 := c.property
  have he : dRel x d n₀ h₀ 2 (Zr 2 c.val) = Zr 3 (dCompact x d n₀ h₀ 2 c.val) :=
    DFunLike.congr_fun (SC08.zeroExtendRelative_chain x d n₀ h₀ 2) _
  rw [hcy,map_zero] at he
  k036_done congrArg Subtype.val he

theorem cycle_closed (c : ↥(Zc)) : dForm (nat c.val.val) = 0 := by
  rw [← relative_form]
  unfold dForm
  rw [← LinearMap.comp_apply,nativeD_pullback,LinearMap.comp_apply]
  have h : nativeD hc 2 (Zr 2 c.val).val = 0 := relative_closed x d p c
  rw [h,map_zero]

theorem cycle_gen (c : ↥(Zc)) (he : cp c.val = zeta x • c.val) :
    odeck 2 (nat c.val.val) = zeta x • nat c.val.val := by
  have e : fdeck 2 (Zr 2 c.val).val = zeta x • (Zr 2 c.val).val := by
    have h := extend_pull x d p 2 c.val
    rw [he,map_smul] at h
    k036_done congrArg Subtype.val h.symm
  rw [← relative_form,← map_smul,← e]
  have heq : (odeck 2).comp (iback 2) = (iback 2).comp (fdeck 2) := by
    change _ = (iback 2).comp (nativeSmoothPullback hc hc
      (capFilledPositiveDeck_smooth x d n₀ h₀) 2)
    rw [Knot036Recovered.comp,Knot036Recovered.comp]
  exact DFunLike.congr_fun heq _

#print axioms mixed_open
#print axioms mixed_open_eq
#print axioms relative_form
#print axioms relative_closed
#print axioms cycle_closed
#print axioms cycle_gen
end Knot036.Tail
end
