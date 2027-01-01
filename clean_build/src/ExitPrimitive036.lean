import TwoSupport036
import CapRetract036
import SectorLift036
import TamePrimitive036
import SigmaCap036
import ExitAct036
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
import InteriorProbe036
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


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck

open SourceOpenCollarGluing
variable (S : ASDSetup.Raw.{u} d.disk (p+1) x.omega)
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d (p+1) S (Nat.succ_pos p) anchor)
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n₀ h₀
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n₀ h₀ S anchor B
local notation "h₂" => P037OutgoingAtlas.smoothManifold x d n₀ h₀ S anchor B hS
local notation "by₂" => outgoingBoundaryChartedSpace x d n₀ h₀

local notation "eₒ" => end_post x d p S hS anchor B
local notation "iₒ" => core_post x d p S hS anchor B
local notation "siₒ" => core_smooth x d p S hS anchor B
local notation "Gₒ" => outgoingCapFiniteDiffeomorph x d S hS anchor h₀ B
local notation "AO" => outgoingNativeAuxiliary_hausdorff x d n₀ h₀
local notation "BY" => boundary_compact x d n₀ h₀
set_option linter.style.haveILetI false

open SC36P035

theorem exit_primitive {k : ℕ} :
    letI := c₂; letI := h₂; letI := by₂
    ∀ a : NForm OO (k+1), dForm a = 0 →
      (∀ K : Set NM, IsCompact K → ∃ u : NForm NM k,
      ∀ q ∈ K, (dForm u).val q = (pb (siₒ) (k+1) a).val q) →
      tame_primitive (eₒ) B.gamma a := by
  letI := c₂
  letI := h₂
  letI := by₂
  letI := AO
  letI := BY
  exact collar_primitive (eₒ) (exit_collared x d p S hS anchor B) (iₒ)
    (exit_inside x d p S hS anchor B) (siₒ)

theorem exit_one :
    letI := c₂; letI := h₂; letI := by₂
    ∀ a : NForm OO 1, dForm a = 0 → tame_primitive (eₒ) B.gamma a := by
  letI := c₂
  letI := h₂
  letI := by₂
  intro a ha
  apply exit_primitive x d p S hS anchor B a ha
  exact exact_one_cap x d p S _ (pb_closed a ha (siₒ))

theorem exit_fixed (hp : 0 < p) :
    letI := c₂; letI := h₂; letI := by₂
    ∀ a : NForm OO 2, dForm a = 0 → pb (Gₒ 1).contMDiff 2 a = a →
      tame_primitive (eₒ) B.gamma a := by
  letI := c₂
  letI := h₂
  letI := by₂
  intro a ha he
  apply exit_primitive x d p S hS anchor B a ha
  apply exact_fixed_cap x d p S hp _ (pb_closed a ha (siₒ))
  exact (exit_apply x d p S hS anchor B hp a).symm.trans (congrArg (pb (siₒ) 2) he)

theorem exit_character (hp : 0 < p)
    (g : (Fin 2 → ℂ) →ₗ[ℂ] NForm NM 2) (hg : cap_probes x d p g) :
    letI := c₂; letI := h₂; letI := by₂
    ∀ a : NForm OO 2, dForm a = 0 → pb (Gₒ 1).contMDiff 2 a = zeta x • a →
      (∀ v h, (cap_int x d p (g v) (pb (siₒ) 2 a) h).re = 0) →
      tame_primitive (eₒ) B.gamma a := by
  letI := c₂
  letI := h₂
  letI := by₂
  intro a ha he ho
  obtain ⟨h,_,hd⟩ := hg.2.2
  apply exit_primitive x d p S hS anchor B a ha
  apply hd _ (pb_closed a ha (siₒ)) _ (fun v => ho v (h v))
  exact (exit_apply x d p S hS anchor B hp a).symm.trans
    ((congrArg (pb (siₒ) 2) he).trans (map_smul _ _ _))

#print axioms exit_primitive
#print axioms exit_one
#print axioms exit_fixed
#print axioms exit_character
end Knot036.Tail
end
