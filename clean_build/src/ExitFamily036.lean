import ExtendClosed036
import K036IncomingHom
import K036OutgoingHom
import SurfaceRows036
import SurfaceRegion036
import OriginalCycles036
import TangentPush036
import ExitPrimitive036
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
local notation "ρo" => capInteriorPositiveDeckHomeomorph x d n₀ h₀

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
local notation "gₒ" => capInteriorPositiveDeck_contMDiff x d n₀ h₀
local notation "AO" => outgoingNativeAuxiliary_hausdorff x d n₀ h₀
set_option linter.style.haveILetI false

open SC36P035

theorem exit_family (hp : 0 < p)
    (I : Task0306.Input) (hcomp : ∃ ell : ℕ, ((p+1:ℕ) : ℝ) * x.omega.val = (ell:ℝ)) :
    letI := c₂; letI := h₂; letI := by₂
    ∃ G : (Fin 2 → ℂ) →ₗ[ℂ] NForm OO 2,
      (∀ v, dForm (G v) = 0 ∧ pb (Gₒ 1).contMDiff 2 (G v) = zeta x • G v) ∧
      (∃ K : Set NM, IsCompact K ∧ ∀ v q, (G v).val q ≠ 0 → q ∈ (iₒ) '' K) ∧
      (∃ h : ∀ v, IsCompact (closure {q : NM | (pb (siₒ) 2 (G v)).val q ≠ 0}),
      (∀ v, v ≠ 0 →
        0 < (cap_int x d p (pb (siₒ) 2 (G v)) (pb (siₒ) 2 (G v)) (h v)).re) ∧
      ∀ a : NForm OO 2, dForm a = 0 → pb (Gₒ 1).contMDiff 2 a = zeta x • a →
        (∀ v, (cap_int x d p (pb (siₒ) 2 (G v)) (pb (siₒ) 2 a) (h v)).re = 0) →
        tame_primitive (eₒ) B.gamma a) := by
  letI := c₂
  letI := h₂
  letI := by₂
  letI := AO
  obtain ⟨g,hg⟩ := cap_probes_exist x d p S hp I hcomp
  obtain ⟨K,hK,h⟩ := hg.2.1
  have eq : (Gₒ 1) ∘ (iₒ) = (iₒ) ∘ (ρo) := funext (exit_first x d p S hS anchor B hp)
  obtain ⟨G,hG,hL⟩ := extend_closed_family (iₒ) (core_src x d p S hS anchor B)
    (siₒ) (Gₒ 1).contMDiff (gₒ) (Gₒ 1).injective (ρo).surjective eq g K hK h (zeta x) hg.1
  refine ⟨G,fun v => (hG v).2,⟨K,hK,hL⟩,?_⟩
  obtain ⟨hs,hp',_⟩ := hg.2.2
  have hs' (v) : IsCompact (closure {q : NM | (pb (siₒ) 2 (G v)).val q ≠ 0}) := by
    rw [(hG v).1]
    exact hs v
  refine ⟨hs',?_,?_⟩
  · intro v hv
    simpa only [(hG v).1] using hp' v hv
  intro a ha he ho
  apply exit_character x d p S hS anchor B hp g hg a ha he
  intro v hc'
  have hv := ho v
  simpa only [(hG v).1] using hv

#print axioms exit_family
end Knot036.Tail
end
