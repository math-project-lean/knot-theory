import P015OutgoingCollarOpen
import P015OutgoingBoundaryNative
import P015OutgoingSmallClock

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualBallSmoothInclusion SourceActualCapSphereCoordinates SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
abbrev OutgoingNativeProductModel :=
  (modelWithCornersSelf ℝ (Fin 3 → ℝ)).prod (modelWithCornersSelf ℝ ℝ)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The complete regular subset of the same original full boundary. -/
def outgoingRegularBoundaryOpen : TopologicalSpace.Opens (OutgoingBoundary x d n) :=
  ⟨{y | y.val.2 ∉ range d.representative},by
    have hc : Continuous (fun y : OutgoingBoundary x d n => y.val.2.val) := by fun_prop
    convert (sourceCapDivisor_closed x d).isOpen_compl.preimage hc using 1
    ext y
    exact not_congr (sourceCap_boundary_iff x d y.val.2).symm⟩

theorem outgoingRegularBoundary_has_cover (y : outgoingRegularBoundaryOpen x d n) :
    ∃ e : CapCyclicComplementCover x d n, capCoverInclusion x d n e = y.val.val.1 := by
  obtain ⟨b,hb⟩ := (outgoingRegularBoundaryFromCover_bijective x d n).2 ⟨y.val,y.property⟩
  refine ⟨b.val.1,?_⟩
  exact congrArg (fun z : OutgoingRegularBoundary x d n => z.val.val.1) hb

/-- On the true regular boundary, the physical sphere readout is smooth in the
same native boundary structure. The lift is never identified with the coarse sphere. -/
theorem outgoingRegularBoundaryPhysical_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 3) ∞
      (fun y : outgoingRegularBoundaryOpen x d n => y.val.val.2) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI := capFilledChartedSpace x d n hn
  have hc : ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 4) ∞
      (fun y : outgoingRegularBoundaryOpen x d n => y.val.val.2.val) := by
    intro y
    obtain ⟨e,he⟩ := outgoingRegularBoundary_has_cover x d n y
    have hπ := capBranchedProjection_ambient_smoothAt_cover x d n hn e
    rw [he] at hπ
    have hf := (outgoingBoundary_cap_smooth x d n hn).contMDiffAt.comp y
      (contMDiff_subtype_val (U := outgoingRegularBoundaryOpen x d n)).contMDiffAt
    have h := hπ.comp y hf
    have hval : (fun z : outgoingRegularBoundaryOpen x d n =>
        (capBranchedProjection x d n z.val.val.1).val) = (fun z => z.val.val.2.val) :=
      funext (fun z => z.val.property)
    change ContMDiffAt (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 4) ∞
      (fun z : outgoingRegularBoundaryOpen x d n => (capBranchedProjection x d n z.val.val.1).val) y at h
    rw [hval] at h
    exact h
  exact hc.codRestrict_sphere (fun y => y.val.val.2.property)

/-- A continuous genuine lift is smooth through the original local projection
inverse wherever it lies in the actual ordinary cap-cover stratum. -/
theorem capRegular_contMDiffAt_lift {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (J : ModelWithCorners ℝ E H)
    (f : M → CapFilledCarrier x d n) (z : M) (hf : ContinuousAt f z)
    (he : f z ∈ range (capCoverInclusion x d n))
    (hphysical : ContMDiffAt J (𝓡 4) ∞
      (fun w => (capBranchedProjection x d n (f w)).val) z) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt J (modelWithCornersEuclideanHalfSpace 4) ∞ f z := by
  letI := capFilledChartedSpace x d n hn
  obtain ⟨e,he⟩ := he
  let P := capProjectionLocalDiffeomorph x d n hn e
  have hsource : f z ∈ P.source := by
    rw [capProjectionLocalDiffeomorph_source,← he]
    exact capFilledCoverChart_mem_source x d n e
  have hlocal : IsLocalDiffeomorphAt (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) ∞ (capBranchedProjection x d n) (f z) := by
    refine ⟨P,hsource,?_⟩
    intro c hc
    exact (capProjectionLocalDiffeomorph_value x d n hn e c
      (by simpa only [P,capProjectionLocalDiffeomorph_source] using hc)).symm
  have hp : ContMDiffAt J (modelWithCornersEuclideanHalfSpace 4) ∞
      (capBranchedProjection x d n ∘ f) z :=
    (actualBall_contMDiffAt_iff_ambient J (capBranchedProjection x d n ∘ f) z).mpr hphysical
  have hg := hlocal.contMDiffAt_localInverse.comp z hp
  apply hg.congr_of_eventuallyEq
  exact (hlocal.localInverse_eventuallyEq_left.comp_tendsto hf).symm

theorem capRegular_has_cover (c : CapFilledCarrier x d n)
    (hc : (capBranchedProjection x d n c).val ∉ sourceCapDivisor x d) :
    c ∈ range (capCoverInclusion x d n) := by
  cases c with
  | inl e => exact ⟨e,rfl⟩
  | inr p =>
    exact False.elim (hc ((capBranchedProjection_divisor_iff x d n _).2 ⟨p,rfl⟩))

/-- The literal original full graph map is native smooth on the entire regular
boundary times the entire actual attachment interval, with no tubular restriction. -/
theorem outgoingFullProductCap_regular_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingRegularBoundaryOpen x d n × capAttachmentTimeOpen x d =>
        (outgoingFullProductMap x d n (z.1.val,z.2)).val.2) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  have hc : Continuous (fun z : outgoingRegularBoundaryOpen x d n × capAttachmentTimeOpen x d =>
      (outgoingFullProductMap x d n (z.1.val,z.2)).val.2) := by
    exact (continuous_snd.comp continuous_subtype_val).comp
      ((outgoingFullProductMap_continuous x d n hn).comp (by fun_prop))
  have hq := outgoingRegularBoundaryPhysical_smooth x d n hn
  have ht : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (Subtype.val : capAttachmentTimeOpen x d → ℝ) := contMDiff_subtype_val
  have hs := (capSphereTimeMap_contMDiff x d).comp (hq.prodMap ht)
  have hval : (fun z : outgoingRegularBoundaryOpen x d n × capAttachmentTimeOpen x d =>
      (capBranchedProjection x d n (outgoingFullProductMap x d n (z.1.val,z.2)).val.2).val) =
      (fun z => capSphereTimeMap x d (z.1.val.val.2,z.2.val)) := by
    funext z
    rw [(outgoingFullProductMap x d n (z.1.val,z.2)).property,outgoingFullProductMap_parameter]
    rfl
  intro z
  apply capRegular_contMDiffAt_lift x d n hn OutgoingNativeProductModel _ z hc.continuousAt
  · apply capRegular_has_cover x d n
    rw [(outgoingFullProductMap x d n (z.1.val,z.2)).property,outgoingFullProductMap_parameter]
    intro hz
    exact z.1.property ((capInteriorCollar_divisor_iff x d (capAttachmentParameter x d (z.1.val.val.2,z.2))).mp hz)
  · rw [hval]
    exact hs z

/-- Same neighborhood shape as the all-axis native construction, now on the
entire original regular boundary. -/
theorem outgoingRegular_exists_native_smooth_neighborhood (y : OutgoingBoundary x d n)
    (hy : y.val.2 ∉ range d.representative) (β : ℝ) (hβ : 0 < β) :
    ∃ δ : ℝ, ∃ haδ : δ ≤ capAttachmentWidth x d, 0 < δ ∧ δ ≤ β ∧
      ∃ U : TopologicalSpace.Opens (OutgoingBoundary x d n), y ∈ U ∧
        letI := outgoingBoundaryChartedSpace x d n hn
        letI := capFilledChartedSpace x d n hn
        ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
          (fun z : U × outgoingSmallTime δ =>
            (outgoingFullProductMap x d n
              (z.1.val,outgoingSmallTimeToAttachment x d δ haδ z.2)).val.2) := by
  let δ := min β (capAttachmentWidth x d)
  have haδ : δ ≤ capAttachmentWidth x d := min_le_right _ _
  refine ⟨δ,haδ,lt_min hβ (capAttachmentWidth_pos x d),min_le_left _ _,
    outgoingRegularBoundaryOpen x d n,hy,?_⟩
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  exact (outgoingFullProductCap_regular_smooth x d n hn).comp
    (contMDiff_id.prodMap (outgoingSmallTimeToAttachment_smooth x d δ haδ))

#print axioms outgoingFullProductCap_regular_smooth
#print axioms outgoingRegular_exists_native_smooth_neighborhood

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
