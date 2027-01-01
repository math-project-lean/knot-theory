import P015OutgoingAxisNeighborhood
import P015OutgoingNativeDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout SourceCapFilledChartedSpace
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube SourceCapFilledProjectionNeighborhood
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open SourceSphereBoundaryDifferential
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubularNeighborhood

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Complete original near-zero native root data, including the explicit inverse
path certificate. The original boundary point and supplied width are retained. -/
theorem outgoingAxis_exists_native_diffeomorphism_data (y : OutgoingBoundary x d n)
    (hy : y.val.2 ∈ range d.representative) (β : ℝ) (hβ : 0 < β) :
    ∃ (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
      (W : Set (CollarNormalSource x d)) (hW : IsOpen W) (δ : ℝ),
      ∃ _hδ : δ ≤ capCollarWidth x d, ∃ _haδ : δ ≤ capAttachmentWidth x d,
      0 < δ ∧ δ ≤ β ∧ y ∈ outgoingNativeBoundaryOpen x d n hn R p a₀ W hW ∧
      ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
        (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p := by
  have hd : (capBranchedProjection x d n y.val.1).val ∈ sourceCapDivisor x d := by
    have hp : (capBranchedProjection x d n y.val.1).val = y.val.2.val := y.property
    rw [hp]
    exact (sourceCap_boundary_iff x d y.val.2).2 hy
  obtain ⟨p,hp⟩ := (capBranchedProjection_divisor_iff x d n y.val.1).1 hd
  have hpb := outgoingAxisBase_boundary x d n p y hp
  have hpreg := capIntrinsicCollarRegion_contains_boundary x d p hpb
  let q := capIntrinsicCollarInverse x d p
  have hqzero : q.2.val = 0 := by
    apply (capCollarParameter_boundary_iff x d q).1
    rw [capIntrinsicCollarInverse_right x d p hpreg]
    exact hpb
  let R := capActualBoundaryRoot x d n hn q.1
  have hqR : q ∈ R.baseSet := by
    have he : q = collarZero x d q.1 := Prod.ext rfl (Subtype.ext hqzero)
    rw [he]
    exact capActualBoundaryRoot_contains x d n hn q.1
  let a₀ : CapSmoothFullDomain x d p := capFullChartAnchor x d p
  have ha : capFullChartMap x d n p a₀ = y.val.1 := (capFullChart_anchor x d n p).trans hp
  have hay : outgoingBoundaryNativeCoordinates x d n hn p a₀ y = a₀ :=
    outgoingBoundaryNativeCoordinates_of_chart x d n hn p a₀ a₀ y ha
  let w : CollarNormalSource x d := (q,0)
  have hwy : outgoingBoundaryCollarCoordinates x d n hn p a₀ y = w := by
    unfold outgoingBoundaryCollarCoordinates
    rw [hay]
    rfl
  have hbase : capCollarParameter x d w.1 ∈ capSmoothSurfaceOpen x d p := by
    rw [capIntrinsicCollarInverse_right x d p hpreg]
    exact a₀.1.property
  have hnormal : w.2 ∈ capSmoothNormalDisk x d := a₀.2.property
  obtain ⟨W,ε,hW,hw,hε,hpath⟩ := outgoingRootPath_exists_window x d n R p w hqR hqzero hbase hnormal
  let δ := min ε (min β (min (capCollarWidth x d) (capAttachmentWidth x d)))
  have hdε : δ ≤ ε := min_le_left _ _
  have hdβ : δ ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hdc : δ ≤ capCollarWidth x d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hda : δ ≤ capAttachmentWidth x d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdpos : 0 < δ := lt_min hε (lt_min hβ (lt_min (capCollarWidth_pos x d) (capAttachmentWidth_pos x d)))
  let U := outgoingNativeBoundaryOpen x d n hn R p a₀ W hW
  have hyU : y ∈ U := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← ha,← capFilledTubeDiffeomorph_actual x d n hn p]
      exact (capFilledTubeDiffeomorph x d n hn p a₀).property
    · rw [hay]
      exact hpreg
    · rw [hwy]
      exact hqR
    · rw [hay]
      change ‖(0 : E2)‖ < tubeRadius d.representative
      simpa only [norm_zero] using tubeRadius_pos d.representative
    · rw [hwy]
      exact hw
  exact ⟨R,p,a₀,W,hW,δ,hdc,hda,hdpos,hdβ,hyU,
    fun v hv s hs t => hpath v hv s (hs.trans_le hdε) t⟩

#print axioms outgoingAxis_exists_native_diffeomorphism_data

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
