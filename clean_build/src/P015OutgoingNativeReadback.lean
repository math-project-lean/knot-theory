import P015OutgoingCapHomeomorph
import P015OutgoingRootReturn

set_option maxHeartbeats 8000000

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
open SourceActualCapNativeBoundaryGerm
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
variable (W : Set (CollarNormalSource x d)) (hW : IsOpen W)
variable (δ : ℝ) (hδ : δ ≤ capCollarWidth x d) (haδ : δ ≤ capAttachmentWidth x d)

abbrev OutgoingNativeSmallSource :=
  outgoingNativeBoundaryOpen x d n hn R p a₀ W hW × outgoingSmallTime δ

def outgoingNativeSmallCapMap (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ) :
    CapFilledCarrier x d n :=
  (outgoingFullProductMap x d n (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ z)).val.2

def outgoingNativeSmallCapOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨range (outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ),
    (outgoingNativeSmallCap_isOpenEmbedding x d n hn R p a₀ W hW δ haδ).isOpen_range⟩

variable (hpath : ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
  (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p)

include hδ hpath

theorem outgoingNativeSmallCap_mem_tube
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) :
    c.val ∈ capFilledSmoothTubeImage x d n hn p := by
  obtain ⟨z,hz⟩ := c.property
  rw [← hz]
  change (outgoingFullProductMap x d n (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ z)).val.2 ∈ _
  rw [outgoingNativeSmallProduct_formula x d n hn R p a₀ W hW δ hδ haδ hpath z]
  change capFullChartMap x d n p
    (outgoingRootMoveCoordinates x d n R p a₀ (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z)) ∈ _
  rw [← capFilledTubeDiffeomorph_actual x d n hn p]
  exact (capFilledTubeDiffeomorph x d n hn p _).property

def outgoingNativeSmallCapToTube
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : capFilledSmoothTubeImage x d n hn p :=
  ⟨c.val,outgoingNativeSmallCap_mem_tube x d n hn R p a₀ W hW δ hδ haδ hpath c⟩

def outgoingNativeSmallCapCoordinates
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : CapSmoothFullDomain x d p := by
  letI := capFilledChartedSpace x d n hn
  exact (capFilledTubeDiffeomorph x d n hn p).symm
    (outgoingNativeSmallCapToTube x d n hn R p a₀ W hW δ hδ haδ hpath c)

theorem outgoingNativeSmallCapCoordinates_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) SourceCapHalfspaceModel.NativeCapProductModel ∞
      (outgoingNativeSmallCapCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath) := by
  letI := capFilledChartedSpace x d n hn
  have ht : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingNativeSmallCapToTube x d n hn R p a₀ W hW δ hδ haδ hpath) := by
    apply (ContMDiff.subtypeVal_comp_iff (capFilledSmoothTubeImage x d n hn p) _).mp
    exact contMDiff_subtype_val
  exact (capFilledTubeDiffeomorph x d n hn p).contMDiff_invFun.comp ht

theorem outgoingNativeSmallCapCoordinates_value
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ)
    (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ)
    (hz : outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ z = c.val) :
    outgoingNativeSmallCapCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c =
      outgoingRootMoveCoordinates x d n R p a₀ (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z) := by
  letI := capFilledChartedSpace x d n hn
  apply (capFilledTubeDiffeomorph x d n hn p).injective
  apply Subtype.ext
  change (capFilledTubeDiffeomorph x d n hn p
    (outgoingNativeSmallCapCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c)).val =
      (capFilledTubeDiffeomorph x d n hn p
        (outgoingRootMoveCoordinates x d n R p a₀ (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z))).val
  rw [outgoingNativeSmallCapCoordinates,Diffeomorph.apply_symm_apply,capFilledTubeDiffeomorph_actual]
  change c.val = outgoingRootMoveCap x d n R p a₀ _
  rw [← hz]
  exact outgoingNativeSmallProduct_formula x d n hn R p a₀ W hW δ hδ haδ hpath z

def outgoingNativeSmallCapCollarCoordinates
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) : CollarNormalSource x d :=
  let a := outgoingNativeSmallCapCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c
  capNativeCollarChart x d (a.1.val,a.2.val)

theorem outgoingNativeSmallCapCollarCoordinates_value
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ)
    (z : OutgoingNativeSmallSource x d n hn R p a₀ W hW δ)
    (hz : outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ z = c.val) :
    outgoingNativeSmallCapCollarCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c =
      outgoingRootMove x d n R (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z) := by
  have hp := hpath (outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val)
    z.1.property.2.2.2.2 (outgoingSmallTimeToCollar x d δ hδ z.2) z.2.property.2 1
  rw [outgoingRootTimePath_one] at hp
  have hv := outgoingRootMoveCoordinates_value x d n R p a₀
    (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z) hp.2.2.2.1 hp.2.2.2.2
  unfold outgoingNativeSmallCapCollarCoordinates
  rw [outgoingNativeSmallCapCoordinates_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
  dsimp only
  rw [hv]
  change (capIntrinsicCollarInverse x d (capCollarParameter x d
    (outgoingRootMove x d n R (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z)).1),
    (outgoingRootMove x d n R (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z)).2) = _
  rw [capIntrinsicCollarInverse_left]

theorem outgoingNativeSmallCapCoordinates_in_region
    (c : outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) :
    (outgoingNativeSmallCapCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath c).1.val ∈ capIntrinsicCollarRegion x d := by
  obtain ⟨z,hz⟩ := c.property
  have hp := hpath (outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val)
    z.1.property.2.2.2.2 (outgoingSmallTimeToCollar x d δ hδ z.2) z.2.property.2 1
  rw [outgoingRootTimePath_one] at hp
  have hv := outgoingRootMoveCoordinates_value x d n R p a₀
    (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z) hp.2.2.2.1 hp.2.2.2.2
  rw [outgoingNativeSmallCapCoordinates_value x d n hn R p a₀ W hW δ hδ haδ hpath c z hz]
  have hb := congrArg Prod.fst hv
  dsimp only at hb
  rw [hb]
  apply (capIntrinsicCollar x d).map_source
  exact (R.depth hp.2.2.1).trans (capNativeCollarWidth_lt x d)

theorem outgoingNativeSmallCapCollarCoordinates_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) CollarNormalModel ∞
      (outgoingNativeSmallCapCollarCoordinates x d n hn R p a₀ W hW δ hδ haδ hpath) := by
  letI := capFilledChartedSpace x d n hn
  intro c
  have h := outgoingNativeSmallCapCoordinates_smooth x d n hn R p a₀ W hW δ hδ haδ hpath c
  have h₁ := (contMDiff_subtype_val (I := KnotHolonomy.Geometry.SurfaceLocalGeometry.boundaryModel)).contMDiffAt.comp c h.fst
  have h₂ := (contMDiff_subtype_val (I := modelWithCornersSelf ℝ E2)).contMDiffAt.comp c h.snd
  exact (capNativeCollarChart_smoothAt x d _
    (outgoingNativeSmallCapCoordinates_in_region x d n hn R p a₀ W hW δ hδ haδ hpath c)).comp c (h₁.prodMk h₂)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
