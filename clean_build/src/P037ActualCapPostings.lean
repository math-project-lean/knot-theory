import P037OutgoingAuxiliaryAtlas
import P037IncomingCapGeometry
import P037PostedDiffeomorphs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
open Set Function Topology Manifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Postings
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037Posted P037SmoothGluing

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

section Outgoing
variable [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "K" => (modelWithCornersEuclideanHalfSpace 4)
local notation "J" => OutgoingNativeProductModel
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => actualGG40SignedTailPosting x d n hn S anchor B
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingCapPosting :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    PartialDiffeomorph K 𝓘(ℝ,E4) U N ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact postingDiffeomorph K 𝓘(ℝ,E4) L (leftInclusion_isOpenEmbedding _)
    (P037OutgoingAtlas.capChart x d n hn)
    (fun p => coverPartialDiffeomorph (P037OutgoingAtlas.charts x d n hn S anchor B)
      (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
      (P037OutgoingAtlas.charts_smooth x d n hn S anchor B hS) (.inl p))
    (P037OutgoingAtlas.capChart_cover x d n hn) (fun _ => rfl)
    (P037OutgoingAtlas.capInterior_nonempty x d n hn)

def outgoingTailPosting :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    PartialDiffeomorph J 𝓘(ℝ,E4) Tail N ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply postingDiffeomorph J 𝓘(ℝ,E4) R
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
    (P037OutgoingAtlas.tailChart x d n hn S anchor B)
    (fun ia => coverPartialDiffeomorph (P037OutgoingAtlas.charts x d n hn S anchor B)
      (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
      (P037OutgoingAtlas.charts_smooth x d n hn S anchor B hS) (.inr ia))
    (P037OutgoingAtlas.tailChart_cover x d n hn S anchor B) (fun _ => rfl)
  obtain ⟨p⟩ := actualOriginalBoundaryCylinder_nonempty x d n
  exact ⟨(p.1,⟨0,neg_lt_zero.mpr B.gamma_pos⟩)⟩

theorem outgoingCapPosting_source :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingCapPosting x d n hn S anchor B hS).source = univ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rfl

theorem outgoingTailPosting_source :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingTailPosting x d n hn S anchor B hS).source = univ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rfl

theorem outgoingCapPosting_value (p : U) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingCapPosting x d n hn S anchor B hS p = L p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rfl

theorem outgoingTailPosting_value (p : Tail) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingTailPosting x d n hn S anchor B hS p = R p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  rfl
end Outgoing

section Incoming
open P037IncomingAuxiliary P037IncomingGeometry
local notation "N" => ActualIncomingNativeCap x d
local notation "Tail" => ActualIncomingTail x d

def incomingCapPosting :
    letI := actualChartedSpace x d
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingCapBall N ∞ := by
  letI := actualChartedSpace x d
  apply postingDiffeomorph (𝓡 4) (𝓡 4) (capPoint x d) (capPoint_isOpenEmbedding x d)
    (fun _ : Unit => P037IncomingGeometry.ballChart)
    (fun _ : Unit => actualDiffeomorphicChart x d (.inl ()))
    (fun p => ⟨(),by change p ∈ (univ : Set incomingCapBall);trivial⟩) (fun _ => rfl)
  exact ⟨⟨0,by simp [incomingCapBall]⟩⟩

def incomingTailPosting :
    letI := actualChartedSpace x d
    PartialDiffeomorph SphereTimeModel (𝓡 4) Tail N ∞ := by
  letI := actualChartedSpace x d
  apply postingDiffeomorph SphereTimeModel (𝓡 4) (tailPoint x d) (tailPoint_isOpenEmbedding x d)
    (P037IncomingGeometry.tailChart x d)
    (fun ia => actualDiffeomorphicChart x d (.inr ia))
    (fun p => by
      obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover p.1
      refine ⟨(i,0),?_⟩
      rw [P037IncomingGeometry.tailChart_source]
      change (p.1,p.2.val) ∈ (P037ActualNative.incomingCylinderChartE4 (i,0)).source
      rw [P037ActualNative.incomingCylinderChartE4_source]
      exact ⟨hi,mem_univ _⟩) (fun _ => rfl)
  exact ⟨(⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ),by simp [UnitS3]⟩,
    ⟨0,neg_lt_zero.mpr (KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment.capAttachmentWidth_pos x d)⟩)⟩

theorem incomingCapPosting_source :
    letI := actualChartedSpace x d
    (incomingCapPosting x d).source = univ := by
  letI := actualChartedSpace x d
  rfl

theorem incomingTailPosting_source :
    letI := actualChartedSpace x d
    (incomingTailPosting x d).source = univ := by
  letI := actualChartedSpace x d
  rfl

theorem incomingCapPosting_value (p : incomingCapBall) :
    letI := actualChartedSpace x d
    incomingCapPosting x d p = capPoint x d p := by
  letI := actualChartedSpace x d
  rfl

theorem incomingTailPosting_value (p : Tail) :
    letI := actualChartedSpace x d
    incomingTailPosting x d p = tailPoint x d p := by
  letI := actualChartedSpace x d
  rfl
end Incoming

#print axioms outgoingCapPosting
#print axioms outgoingTailPosting
#print axioms incomingCapPosting
#print axioms incomingTailPosting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Postings
