import P037IncomingCapAction
import P037IncomingShortAtlas
import P037ActualCapPostings
import P037FiniteDeckSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 GG41Original GG41Product
open P037IncomingAuxiliary P037OriginalFlat P037Postings P037Posted P037SmoothGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingMetricDeck001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem nativeRotation_smooth (c : Circle) :
    letI := actualChartedSpace x d
    ContMDiff (𝓡 4) (𝓡 4) ∞ (nativeRotation x d c) := by
  letI := actualChartedSpace x d
  intro p
  have hp : p ∈ range (capPoint x d) ∪ range (tailPoint x d) := by
    rw [cap_tail_cover]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact smoothAt_of_posting (𝓡 4) (𝓡 4) (incomingCapPosting x d)
      (incomingCapPosting_source x d) (nativeRotation x d c) (incomingMetricBallRotation c)
      (incomingMetricBallRotation c).contMDiff (nativeRotation_cap x d c) a
  · exact smoothAt_of_posting SphereTimeModel (𝓡 4) (incomingTailPosting x d)
      (incomingTailPosting_source x d) (nativeRotation x d c) (tailRotation x d c)
      ((incomingNativeSphereRotation_smooth c).prodMap contMDiff_id)
      (nativeRotation_tail x d c) q

def finiteDiffeomorph (n : ℕ) [NeZero n] (k : ZMod n) :
    letI := actualChartedSpace x d
    Diffeomorph (𝓡 4) (𝓡 4) (ActualIncomingNativeCap x d) (ActualIncomingNativeCap x d) ∞ := by
  letI := actualChartedSpace x d
  exact nativeFiniteDiffeomorph (𝓡 4) (positiveDeck x d n)
    (nativeRotation_smooth x d (deckCircle n 1)) (positiveDeck_period x d n (NeZero.pos n)) k

theorem finiteDiffeomorph_value (n : ℕ) [NeZero n] (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    letI := actualChartedSpace x d
    finiteDiffeomorph x d n k p = finiteDeck x d k p := by
  letI := actualChartedSpace x d
  rfl

section Short
open P037IncomingShort
variable (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)

def shortCapPosting :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingCapBall (ActualIncomingNativeCap x d) ∞ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  apply postingDiffeomorph (𝓡 4) (𝓡 4) (capPoint x d) (capPoint_isOpenEmbedding x d)
    (fun _ : Unit => ballChart)
    (fun _ : Unit => coverPartialDiffeomorph (charts x d β hβ hβw)
      (charts_cover x d β hβ hβw) (charts_smooth x d β hβ hβw) (.inl ()))
    (fun p => ⟨(),mem_univ p⟩) (fun _ => rfl)
  exact ⟨⟨0,by simp [incomingCapBall]⟩⟩

def shortTailPosting :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    PartialDiffeomorph SphereTimeModel (𝓡 4) (ShortTail β) (ActualIncomingNativeCap x d) ∞ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  apply postingDiffeomorph SphereTimeModel (𝓡 4) (shortTailPoint x d β hβw)
    (shortTailPoint_isOpenEmbedding x d β hβw) (P037IncomingShort.tailChart x d β hβ)
    (fun ia => coverPartialDiffeomorph (charts x d β hβ hβw)
      (charts_cover x d β hβ hβw) (charts_smooth x d β hβ hβw) (.inr ia))
    (tailChart_cover x d β hβ hβw) (fun _ => rfl)
  exact ⟨(⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ),by simp [UnitS3]⟩,
    ⟨0,neg_lt_zero.mpr hβ⟩)⟩

theorem shortCapPosting_source :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    (shortCapPosting x d β hβ hβw).source = univ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  rfl

theorem shortTailPosting_source :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    (shortTailPosting x d β hβ hβw).source = univ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  rfl

theorem shortCapPosting_value (a : incomingCapBall) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    shortCapPosting x d β hβ hβw a = capPoint x d a := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  rfl

theorem shortTailPosting_value (q : ShortTail β) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    shortTailPosting x d β hβ hβw q = shortTailPoint x d β hβw q := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  rfl

def shortTailRotation (c : Circle) : ShortTail β ≃ₜ ShortTail β :=
  (incomingNativeSphereRotation c).prodCongr (Homeomorph.refl _)

theorem nativeRotation_shortTail (c : Circle) (q : ShortTail β) :
    nativeRotation x d c (shortTailPoint x d β hβw q) =
      shortTailPoint x d β hβw (shortTailRotation β c q) :=
  nativeRotation_tail x d c (tailInclusion x d β hβw q)

theorem nativeRotation_short_smooth (c : Circle) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    ContMDiff (𝓡 4) (𝓡 4) ∞ (nativeRotation x d c) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  intro p
  have hp : p ∈ range (capPoint x d) ∪ range (shortTailPoint x d β hβw) := by
    rw [cap_shortTail_cover x d β hβ hβw]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact smoothAt_of_posting (𝓡 4) (𝓡 4) (shortCapPosting x d β hβ hβw)
      (shortCapPosting_source x d β hβ hβw) (nativeRotation x d c) (incomingMetricBallRotation c)
      (incomingMetricBallRotation c).contMDiff (nativeRotation_cap x d c) a
  · exact smoothAt_of_posting SphereTimeModel (𝓡 4) (shortTailPosting x d β hβ hβw)
      (shortTailPosting_source x d β hβ hβw) (nativeRotation x d c) (shortTailRotation β c)
      ((incomingNativeSphereRotation_smooth c).prodMap contMDiff_id)
      (nativeRotation_shortTail x d β hβw c) q

def shortFiniteDiffeomorph (n : ℕ) [NeZero n] (k : ZMod n) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    Diffeomorph (𝓡 4) (𝓡 4) (ActualIncomingNativeCap x d) (ActualIncomingNativeCap x d) ∞ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact nativeFiniteDiffeomorph (𝓡 4) (positiveDeck x d n)
    (nativeRotation_short_smooth x d β hβ hβw (deckCircle n 1))
    (positiveDeck_period x d n (NeZero.pos n)) k

theorem shortFiniteDiffeomorph_value (n : ℕ) [NeZero n] (k : ZMod n)
    (p : ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    shortFiniteDiffeomorph x d β hβ hβw n k p = finiteDeck x d k p := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  rfl
end Short

#print axioms nativeRotation_smooth
#print axioms shortCapPosting
#print axioms shortTailPosting
#print axioms shortFiniteDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
