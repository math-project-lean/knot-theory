import P015OutgoingNativeRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

theorem outgoingBoundaryNativeCoordinates_of_chart (p : CapSurface x)
    (a₀ a : CapSmoothFullDomain x d p) (y : OutgoingBoundary x d n)
    (ha : capFullChartMap x d n p a = y.val.1) :
    outgoingBoundaryNativeCoordinates x d n hn p a₀ y = a := by
  letI := capFilledChartedSpace x d n hn
  have hy : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p := by
    rw [← ha,← capFilledTubeDiffeomorph_actual x d n hn p]
    exact (capFilledTubeDiffeomorph x d n hn p a).property
  apply (capFilledTubeDiffeomorph x d n hn p).injective
  apply Subtype.ext
  change (capFilledTubeDiffeomorph x d n hn p
    (outgoingBoundaryNativeCoordinates x d n hn p a₀ y)).val =
      (capFilledTubeDiffeomorph x d n hn p a).val
  rw [capFilledTubeDiffeomorph_actual,capFilledTubeDiffeomorph_actual,
    outgoingBoundaryNativeCoordinates_value x d n hn p a₀ y hy]
  exact ha.symm

/-- Every original outgoing divisor point has a genuine open full boundary
neighborhood and a positive physical time interval on which the actual full
graph is native smooth. The width can be chosen below any supplied original
positive collar bound. -/
theorem outgoingAxis_exists_native_smooth_neighborhood (y : OutgoingBoundary x d n)
    (hy : y.val.2 ∈ range d.representative) (β : ℝ) (hβ : 0 < β) :
    ∃ δ : ℝ, ∃ haδ : δ ≤ capAttachmentWidth x d, 0 < δ ∧ δ ≤ β ∧
      ∃ U : TopologicalSpace.Opens (OutgoingBoundary x d n), y ∈ U ∧
        letI := outgoingBoundaryChartedSpace x d n hn
        letI := capFilledChartedSpace x d n hn
        ContMDiff ((modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ))
          (modelWithCornersEuclideanHalfSpace 4) ∞
          (fun z : U × outgoingSmallTime δ =>
            (outgoingFullProductMap x d n
              (z.1.val,outgoingSmallTimeToAttachment x d δ haδ z.2)).val.2) := by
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
  refine ⟨δ,hda,hdpos,hdβ,U,hyU,?_⟩
  exact outgoingNativeSmallProduct_cap_smooth x d n hn R p a₀ W hW δ hdc hda
    (fun v hv s hs t => hpath v hv s (hs.trans_le hdε) t)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
