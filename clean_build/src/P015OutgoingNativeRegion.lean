import P015OutgoingBoundaryZero
import P015OutgoingRootNeighborhood
import P015OutgoingSmallClock

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout SourceCapFilledChartedSpace
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubularNeighborhood

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
variable (W : Set (CollarNormalSource x d))

def outgoingNativeBoundarySet : Set (OutgoingBoundary x d n) :=
  {y | y.val.1 ∈ capFilledSmoothTubeImage x d n hn p ∧
    (outgoingBoundaryNativeCoordinates x d n hn p a₀ y).1.val ∈ capIntrinsicCollarRegion x d ∧
    (outgoingBoundaryCollarCoordinates x d n hn p a₀ y).1 ∈ R.baseSet ∧
    ‖(outgoingBoundaryNativeCoordinates x d n hn p a₀ y).2.val‖ < tubeRadius d.representative ∧
    outgoingBoundaryCollarCoordinates x d n hn p a₀ y ∈ W}

theorem outgoingNativeBoundarySet_isOpen (hW : IsOpen W) :
    IsOpen (outgoingNativeBoundarySet x d n hn R p a₀ W) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have ha := (outgoingBoundaryNativeCoordinates_smoothAt x d n hn p a₀ y hy.1).continuousAt
  have hw := (outgoingBoundaryCollarCoordinates_smoothAt x d n hn p a₀ y hy.1 hy.2.1).continuousAt
  have hb : ContinuousAt (fun y => (outgoingBoundaryNativeCoordinates x d n hn p a₀ y).1.val) y :=
    continuous_subtype_val.continuousAt.comp ha.fst
  have hv : ContinuousAt (fun y => (outgoingBoundaryNativeCoordinates x d n hn p a₀ y).2.val) y :=
    continuous_subtype_val.continuousAt.comp ha.snd
  have h₁ : ∀ᶠ z in 𝓝 y, z.val.1 ∈ capFilledSmoothTubeImage x d n hn p :=
    (outgoingBoundary_cap_smooth x d n hn y).continuousAt.preimage_mem_nhds
      ((capFilledSmoothTubeImage x d n hn p).isOpen.mem_nhds hy.1)
  have h₂ : ∀ᶠ z in 𝓝 y,
      (outgoingBoundaryNativeCoordinates x d n hn p a₀ z).1.val ∈ capIntrinsicCollarRegion x d :=
    hb.preimage_mem_nhds ((capIntrinsicCollarRegion_isOpen x d).mem_nhds hy.2.1)
  have h₃ : ∀ᶠ z in 𝓝 y,
      (outgoingBoundaryCollarCoordinates x d n hn p a₀ z).1 ∈ R.baseSet :=
    hw.fst.preimage_mem_nhds (R.baseSet_open.mem_nhds hy.2.2.1)
  have h₄ : ∀ᶠ z in 𝓝 y,
      ‖(outgoingBoundaryNativeCoordinates x d n hn p a₀ z).2.val‖ < tubeRadius d.representative :=
    (continuous_norm.continuousAt.comp hv).preimage_mem_nhds (isOpen_Iio.mem_nhds hy.2.2.2.1)
  have h₅ : ∀ᶠ z in 𝓝 y, outgoingBoundaryCollarCoordinates x d n hn p a₀ z ∈ W :=
    hw.preimage_mem_nhds (hW.mem_nhds hy.2.2.2.2)
  exact h₁.and (h₂.and (h₃.and (h₄.and h₅)))

def outgoingNativeBoundaryOpen (hW : IsOpen W) : TopologicalSpace.Opens (OutgoingBoundary x d n) :=
  ⟨outgoingNativeBoundarySet x d n hn R p a₀ W,outgoingNativeBoundarySet_isOpen x d n hn R p a₀ W hW⟩

def outgoingNativeSmallProduct (hW : IsOpen W) (δ : ℝ) (hδ : δ ≤ capAttachmentWidth x d)
    (z : outgoingNativeBoundaryOpen x d n hn R p a₀ W hW × outgoingSmallTime δ) :
    OutgoingProductCollar x d n :=
  (z.1.val,outgoingSmallTimeToAttachment x d δ hδ z.2)

def outgoingNativeSmallInput (hW : IsOpen W) (δ : ℝ) (hδ : δ ≤ capCollarWidth x d)
    (z : outgoingNativeBoundaryOpen x d n hn R p a₀ W hW × outgoingSmallTime δ) :
    CollarNormalSource x d × CapCollarSource x d :=
  let w := outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val
  (w,(w.1.1,outgoingSmallTimeToCollar x d δ hδ z.2))

theorem outgoingNativeSmallProduct_formula (hW : IsOpen W) (δ : ℝ)
    (hδ : δ ≤ capCollarWidth x d) (haδ : δ ≤ capAttachmentWidth x d)
    (hpath : ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
      (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p)
    (z : outgoingNativeBoundaryOpen x d n hn R p a₀ W hW × outgoingSmallTime δ) :
    (outgoingFullProductMap x d n (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ z)).val.2 =
      outgoingRootMoveCap x d n R p a₀ (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ z) := by
  let a := outgoingBoundaryNativeCoordinates x d n hn p a₀ z.1.val
  let w := outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val
  let s := outgoingSmallTimeToCollar x d δ hδ z.2
  have hy := z.1.property
  have hav := outgoingBoundaryNativeCoordinates_value x d n hn p a₀ z.1.val hy.1
  have hzero := outgoingNativeBoundary_time_zero x d n R p a z.1.val hav hy.2.1 hy.2.2.1 hy.2.2.2.1
  have hp (t : unitInterval) := hpath w hy.2.2.2.2 s z.2.property.2 t
  exact outgoingFullProductMap_native_formula x d n R hn p a₀ a
    (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ z) hav hy.2.1 hy.2.2.1 hzero s rfl
    (fun t => (hp t).2.1) (fun t => (hp t).2.2.1)
    (fun t => (hp t).2.2.2.1) (fun t => (hp t).2.2.2.2)

theorem outgoingNativeSmallInput_smooth (hW : IsOpen W) (δ : ℝ) (hδ : δ ≤ capCollarWidth x d) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ))
      (CollarNormalModel.prod CapCollarModel) ∞
      (outgoingNativeSmallInput x d n hn R p a₀ W hW δ hδ) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  intro z
  have hinc : ContMDiffAt ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ (fun z : outgoingNativeBoundaryOpen x d n hn R p a₀ W hW × outgoingSmallTime δ => z.1.val) z :=
    contMDiff_subtype_val.contMDiffAt.comp z contMDiffAt_fst
  have hw := (outgoingBoundaryCollarCoordinates_smoothAt x d n hn p a₀ z.1.val
    z.1.property.1 z.1.property.2.1).comp z hinc
  have hs : ContMDiffAt ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersEuclideanHalfSpace 1) ∞
      (fun z : outgoingNativeBoundaryOpen x d n hn R p a₀ W hW × outgoingSmallTime δ =>
        outgoingSmallTimeToCollar x d δ hδ z.2) z :=
    (outgoingSmallTimeToCollar_smooth x d δ hδ).contMDiffAt.comp z contMDiffAt_snd
  exact hw.prodMk (hw.fst.fst.prodMk hs)

/-- Actual original native smoothness of the full graph on a genuine open
boundary neighborhood times a positive physical time interval. Axis points
and every sheet use the same root and native chart in this proof. -/
theorem outgoingNativeSmallProduct_cap_smooth (hW : IsOpen W) (δ : ℝ)
    (hδ : δ ≤ capCollarWidth x d) (haδ : δ ≤ capAttachmentWidth x d)
    (hpath : ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
      (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p) :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z => (outgoingFullProductMap x d n
        (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ haδ z)).val.2) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  intro z
  have hp := hpath (outgoingBoundaryCollarCoordinates x d n hn p a₀ z.1.val)
    z.1.property.2.2.2.2 (outgoingSmallTimeToCollar x d δ hδ z.2) z.2.property.2 1
  rw [outgoingRootTimePath_one] at hp
  have hs := (outgoingRootMoveCap_smoothAt x d n R hn p a₀ _ hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2).comp z
    (outgoingNativeSmallInput_smooth x d n hn R p a₀ W hW δ hδ z)
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (outgoingNativeSmallProduct_formula x d n hn R p a₀ W hW δ hδ haδ hpath)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
