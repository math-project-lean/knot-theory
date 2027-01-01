import P037ActualCapPostings
import GG39bOutgoingBoundaryDeckSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
open Set Function Topology Manifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingDeck
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledDeckSmooth
open Geometry.GG41Original Geometry.GG41Product Geometry.GG25Canonical
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037Postings P037Posted

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "K" => (modelWithCornersEuclideanHalfSpace 4)
local notation "J" => OutgoingNativeProductModel
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem capDeck_smooth : ContMDiff K K ∞ (outgoingActualPositiveDeckInterior x d n) := by
  apply (ContMDiff.subtypeVal_comp_iff U (outgoingActualPositiveDeckInterior x d n)).mp
  exact (capFilledPositiveDeck_smooth x d n (NeZero.pos n)).comp contMDiff_subtype_val

def shortTailDeck (q : Tail) : Tail := (originalFullBoundaryDeck x d n hn q.1,q.2)

theorem shortTailDeck_smooth : ContMDiff J J ∞ (shortTailDeck x d n hn S anchor B) := by
  exact ((GG39bActualDeck.outgoingPositive_smooth x d n (NeZero.pos n)).comp
    contMDiff_fst).prodMk contMDiff_snd

theorem shortTailDeck_posting (q : Tail) :
    outgoingActualPositiveDeck x d n hn (actualGG40SignedTailPosting x d n hn S anchor B q) =
      actualGG40SignedTailPosting x d n hn S anchor B (shortTailDeck x d n hn S anchor B q) :=
  outgoingActualPositiveDeck_on_tail x d n hn _

include hS in
/-- Smoothness of the genuine original positive deck on the whole auxiliary
native cap, including the axis and the actual signed seam. -/
theorem positiveDeck_smooth :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (outgoingActualPositiveDeck x d n hn) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  intro z
  have hz : z ∈ range (leftInclusion (outgoingActualNativeOverlap x d n hn)) ∪
      range (actualGG40SignedTailPosting x d n hn S anchor B) := by
    rw [actualGG40SignedTailPosting_cover];trivial
  rcases hz with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact smoothAt_of_posting K 𝓘(ℝ,E4)
      (outgoingCapPosting x d n hn S anchor B hS)
      (outgoingCapPosting_source x d n hn S anchor B hS)
      (outgoingActualPositiveDeck x d n hn) (outgoingActualPositiveDeckInterior x d n)
      (capDeck_smooth x d n) (outgoingActualPositiveDeck_on_left x d n hn) a
  · exact smoothAt_of_posting J 𝓘(ℝ,E4)
      (outgoingTailPosting x d n hn S anchor B hS)
      (outgoingTailPosting_source x d n hn S anchor B hS)
      (outgoingActualPositiveDeck x d n hn) (shortTailDeck x d n hn S anchor B)
      (shortTailDeck_smooth x d n hn S anchor B)
      (shortTailDeck_posting x d n hn S anchor B) q

#print axioms positiveDeck_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingDeck
