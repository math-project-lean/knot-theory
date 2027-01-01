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
import CycleSupport036
import InteriorCycle036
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
local notation "cp" => compactPull x d p 2
local notation "qc" => (show ↥(Zc) →ₗ[ℂ] C₀ from (Bc).mkQ)
local notation "Q₀" => (show C₀ →ₛₗ[starRingEnd ℂ] (C₀ →ₗ[ℂ] ℂ) from SC04.actualCompactQ x d n₀ h₀)

local instance (k : ℕ) : AddCommGroup (Hc x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (Hc x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance

def cap_top_product (a b : NForm NM 2)
    (ha : IsCompact (closure {q : NM | a.val q ≠ 0})) :
    ↥(SC02.actualCompactNativeTopForms x d n₀ h₀) :=
  SC03.actualCompactFirstMiddleWedge x d n₀ h₀
    (cap_retain x d p 2 a) (cap_retain x d p 2 b) ha

theorem cap_top_value (a b : NForm NM 2)
    (ha : IsCompact (closure {q : NM | a.val q ≠ 0})) (q : NM) :
    (cap_top_product x d p a b ha).val.val q =
      SC03.complexWedge₂₂ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap
        (a.val q)) (b.val q) := rfl

def cap_int (a b : NForm NM 2)
    (ha : IsCompact (closure {q : NM | a.val q ≠ 0})) : ℂ :=
  SC04.originalMixedScale n₀ * (actualSC02 x d n₀ h₀).Tplus
    (cap_top_product x d p a b ha)

def open_char {k : ℕ} (a : NForm NM k) : Prop := odeck k a = zeta x • a

def cap_probes (g : (Fin 2 → ℂ) →ₗ[ℂ] NForm NM 2) : Prop :=
  (∀ v, dForm (g v) = 0 ∧ open_char x d p (g v)) ∧
  (∃ K : Set NM, IsCompact K ∧ ∀ v q, (g v).val q ≠ 0 → q ∈ K) ∧
  ∃ h : ∀ v, IsCompact (closure {q : NM | (g v).val q ≠ 0}),
    (∀ v, v ≠ 0 → 0 < (cap_int x d p (g v) (g v) (h v)).re) ∧
    ∀ a : NForm NM 2, dForm a = 0 → open_char x d p a →
    (∀ v, (cap_int x d p (g v) a (h v)).re = 0) →
    ∀ K : Set NM, IsCompact K → ∃ u : NForm NM 1, ∀ q ∈ K, (dForm u).val q = a.val q

variable (raw : ASDSetup.Raw.{u} d.disk (p+1) x.omega)

include raw in
theorem exact_char_cap (hp : 0 < p) (hz : zeta x ^ n₀ = 1)
    (g : α →ₗ[ℂ] ↥(Zc))
    (h : ∀ v, cp (g v).val = zeta x • (g v).val)
    (hg : ∀ v, v ≠ 0 → 0 < (Q₀ (qc (g v)) (qc (g v))).re) :
    cap_probes x d p ((open_cycle x d p).comp g) := by
  obtain ⟨L,hL,hm⟩ := cycle_support x d p g
  refine ⟨fun v => ⟨cycle_closed x d p (g v), cycle_gen x d p (g v) (h v)⟩,
    ⟨L,hL,hm⟩,fun v => (g v).val.property,?_,?_⟩
  · intro v hv
    have hq := hg v hv
    rw [q_read] at hq
    k036_done hq
  intro a ha he ho K hK
  obtain ⟨b,hb,hs,hb'⟩ := cap_sector x d p (zeta x) hz a ha he (K ∪ L) (hK.union hL)
  apply exact_back x d p b a K (fun q hq => hb' q (Or.inl hq))
  apply _root_.Knot036.Membrane.primitive_character x d p raw hp g h hg b hb hs
  intro v
  rw [mixed_open_eq x d p (g v).val a b (fun q hq => hb' q (Or.inr (hm v q hq)))]
  k036_done ho v

include raw in
theorem cap_probes_exist (hp : 0 < p)
    (I : Task0306.Input) (hcomp : ∃ ell : ℕ, ((p+1:ℕ) : ℝ) * x.omega.val = (ell:ℝ)) :
    ∃ g : (Fin 2 → ℂ) →ₗ[ℂ] NForm NM 2, cap_probes x d p g := by
  have hz := zeta_root x (p+1) hcomp
  obtain ⟨g,hg,hg',_⟩ := compact_lift x d p hz
    (_root_.Knot036.Membrane.actual_compact_sector x d p I hcomp raw)
  exact ⟨_,exact_char_cap x d p raw hp hz g hg hg'⟩

#print axioms cap_top_product
#print axioms cap_top_value
#print axioms cap_int
#print axioms open_char
#print axioms cap_probes
#print axioms exact_char_cap
#print axioms cap_probes_exist
end Knot036.Tail
end
