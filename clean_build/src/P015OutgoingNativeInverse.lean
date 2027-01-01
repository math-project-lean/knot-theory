import P015OutgoingNativeReadback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph SourceActualCapNormalCharts
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceActualCapNativeChartReadout
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
variable (W : Set (CollarNormalSource x d)) (hW : IsOpen W)
variable (δ : ℝ) (hδ : δ ≤ capCollarWidth x d) (haδ : δ ≤ capAttachmentWidth x d)
variable (hpath : ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
  (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p)

include hδ hpath

theorem outgoingNativeSmallCapCollarCoordinates_mem_zeroOpen
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) :
    outgoingNativeSmallCapCollarCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c ∈
      outgoingRootZeroOpen x d n R p := by
  obtain ⟨z,hz⟩ := c.property
  rw [outgoingNativeSmallCapCollarCoordinates_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
  let a := outgoingBoundaryNativeCoordinates x d n hn p a₀ z.1.val
  let w := outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val
  have hav := outgoingBoundaryNativeCoordinates_value x d n hn p a₀ z.1.val z.1.property.1
  have hzero := outgoingNativeBoundary_time_zero x d n R p a z.1.val hav
    z.1.property.2.1 z.1.property.2.2.1 z.1.property.2.2.2.1
  have hp := hpath w z.1.property.2.2.2.2
    (outgoingSmallTimeToCollar x d δ hδ z.2) z.2.property.2 1
  rw [outgoingRootTimePath_one] at hp
  apply outgoingRootMove_mem_zeroOpen x d n R p w _ z.1.property.2.2.1 hzero
  · change capCollarParameter x d (capIntrinsicCollarInverse x d a.1.val) ∈ _
    rw [capIntrinsicCollarInverse_right x d a.1.val z.1.property.2.1]
    exact a.1.property
  · exact a.2.property
  · exact hp.2.1
  · exact hp.2.2.1

def outgoingNativeSmallCapZeroCoordinates
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : outgoingRootZeroOpen x d n R p :=
  ⟨outgoingNativeSmallCapCollarCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c,
    outgoingNativeSmallCapCollarCoordinates_mem_zeroOpen x d n hn R p a₀ W hW δ hδ haδ hpath c⟩

theorem outgoingNativeSmallCapZeroCoordinates_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) CollarNormalModel ∞
      (outgoingNativeSmallCapZeroCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (outgoingRootZeroOpen x d n R p) _).mp
  exact outgoingNativeSmallCapCollarCoordinates_smooth x d n hn R p a₀ W hW δ hδ haδ hpath

def outgoingNativeSmallCapBoundary
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : OutgoingBoundary x d n :=
  outgoingRootZeroBoundary x d n R p a₀
    (outgoingNativeSmallCapZeroCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c)

theorem outgoingNativeSmallCapBoundary_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (outgoingNativeSmallCapBoundary x d n hn R p a₀ W hW δ hδ haδ hpath) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingRootZeroBoundary_smooth x d n hn R p a₀).comp
    (outgoingNativeSmallCapZeroCoordinates_smooth x d n hn R p a₀ W hW δ hδ haδ hpath)

theorem outgoingNativeSmallCapBoundary_value
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ)
    (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ)
    (hz : outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ z = c.val) :
    outgoingNativeSmallCapBoundary x d n hn R p a₀ W hW δ hδ haδ hpath c = z.1.val := by
  let a := outgoingBoundaryNativeCoordinates x d n hn p a₀ z.1.val
  let w := outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val
  let s := outgoingSmallTimeToCollar x d δ hδ z.2
  have hav := outgoingBoundaryNativeCoordinates_value x d n hn p a₀ z.1.val z.1.property.1
  have hzero := outgoingNativeBoundary_time_zero x d n R p a z.1.val hav
    z.1.property.2.1 z.1.property.2.2.1 z.1.property.2.2.2.1
  have hp := hpath w z.1.property.2.2.2.2 s z.2.property.2 1
  rw [outgoingRootTimePath_one] at hp
  have hv := outgoingNativeSmallCapCollarCoordinates_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz
  change outgoingNativeSmallCapCollarCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c =
    outgoingRootMove x d n R (w,(w.1.1,s)) at hv
  have hm : outgoingRootMove x d n R (w,(w.1.1,s)) ∈ outgoingRootZeroOpen x d n R p := by
    rw [← hv]
    exact outgoingNativeSmallCapCollarCoordinates_mem_zeroOpen x d n hn R p a₀ W hW δ hδ haδ hpath c
  have he : outgoingNativeSmallCapZeroCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c =
      ⟨outgoingRootMove x d n R (w,(w.1.1,s)),hm⟩ := Subtype.ext hv
  unfold outgoingNativeSmallCapBoundary
  rw [he]
  exact outgoingRootZeroBoundary_of_move x d n R p a₀ a z.1.val hav z.1.property.2.1
    z.1.property.2.2.1 hzero s hp.2.1 hp.2.2.1 hm

def outgoingNativeSmallCapClock
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : ℝ :=
  (outgoingNativeSmallCapCollarCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c).1.2.val

theorem outgoingNativeSmallCapClock_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (outgoingNativeSmallCapClock x d n hn R p a₀ W hW δ hδ haδ hpath) := by
  letI := capFilledChartedSpace x d n hn
  exact contMDiff_subtypeVal_Icc.comp
    (outgoingNativeSmallCapCollarCoordinates_smooth x d n hn R p a₀ W hW δ hδ haδ hpath).fst.snd

theorem outgoingNativeSmallCapClock_value
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ)
    (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ)
    (hz : outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ z = c.val) :
    outgoingNativeSmallCapClock x d n hn R p a₀ W hW δ hδ haδ hpath c = z.2.val := by
  have hp := hpath (outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val)
    z.1.property.2.2.2.2 (outgoingSmallTimeToCollar x d δ hδ z.2) z.2.property.2 1
  rw [outgoingRootTimePath_one] at hp
  unfold outgoingNativeSmallCapClock
  rw [outgoingNativeSmallCapCollarCoordinates_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
  rw [outgoingRootMove_base x d n R
    (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z) hp.2.1 hp.2.2.1]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
