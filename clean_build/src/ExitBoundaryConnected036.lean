import OneFibre036
import CollarConnect036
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
local notation "Yₒ" => OutgoingBoundary x d n₀

set_option linter.style.haveILetI false

open Geometry.GG25Canonical SourceActualCapBoundaryParameter SourceCapFilledDeckPeriod
open SourceCapProjectionMatchingNeighborhood SourceCapFullDiskTransition

theorem exit_boundary_connected : ConnectedSpace (OutgoingBoundary x d (p+1)) := by
  letI := sphere_connected
  letI := boundary_compact x d n₀ h₀
  let f := fun q : Yₒ => q.val.2
  let D := originalFullBoundaryDeck x d n₀ h₀
  have hr (a b : Yₒ) (he : f a = f b) :
      ∃ k : ℕ, (⇑D)^[k] a = b := by
    have hh : capBranchedProjection x d n₀ b.val.1 = capBranchedProjection x d n₀ a.val.1 := by
      apply Subtype.ext
      exact b.property.trans ((congrArg Subtype.val he.symm).trans a.property.symm)
    obtain ⟨j,hj⟩ := (Geometry.GG02.originalFullCapProjection_fiber_iff_orbit x d n₀ h₀ _ _).mp hh
    have hp : Semiconj (fun q : Yₒ => q.val.1) (⇑D) (capFilledPositiveDeck x d n₀) := fun _ => rfl
    have hq : Semiconj f (⇑D) id := fun _ => rfl
    refine ⟨j.val,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact ((hp.iterate_right j.val) a).trans hj.symm
    · exact ((hq.iterate_right j.val) a).trans (by rw [Function.iterate_id]; exact he)
  apply one_fibre f (continuous_subtype_val.snd)
  · intro z
    let y : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4 :=
      ⟨z.val, Metric.sphere_subset_closedBall z.property⟩
    obtain ⟨a,ha⟩ := capBranchedProjection_surjective x d n₀ y
    exact ⟨⟨(a,z),congrArg Subtype.val ha⟩,rfl⟩
  · intro a b h
    obtain ⟨k,hk⟩ := hr a b h
    refine ⟨(⇑D)^[k],D.continuous.iterate k,hk,fun z => ?_⟩
    have hq : Semiconj f (⇑D) id := fun _ => rfl
    exact ((hq.iterate_right k) z).trans (by rw [Function.iterate_id]; rfl)
  · let a := (sourceCapBoundaryMap x d) 1
    let y := capBranchInclusion x d n₀ a
    let u : Yₒ := ⟨(y,d.representative 1),(capBranchedProjection_axis x d n₀ a).trans
      (sourceCapBoundaryMap_cap_value x d 1)⟩
    refine ⟨u,fun v hv => ?_⟩
    have he : capBranchedProjection x d n₀ v.val.1 = capBranchedProjection x d n₀ y := by
      exact Subtype.ext (v.property.trans ((congrArg Subtype.val hv.symm).trans u.property.symm))
    obtain ⟨j,hj⟩ := (Geometry.GG02.originalFullCapProjection_fiber_iff_orbit x d n₀ h₀ _ _).mp he
    exact Subtype.ext (Prod.ext (hj.trans (capFilledPositiveDeck_iterate_axis x d n₀ a j.val)).symm hv)

#print axioms exit_boundary_connected
end Knot036.Tail
end
