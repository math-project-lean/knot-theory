import KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalMeasure
import KnotHolonomy.ContractRevision20261110.SourceOriginalCapBoundaryNull
import KnotHolonomy.ContractRevision20261109.SourceCapProjectionMatchingNeighborhood
import KnotHolonomy.ContractRevision20261109.SourceCapBranchMeasure

/-! Global physical-image equality for the SAME normalized cap quotient
on the SAME matching V, including its physical sphere boundary. The
original boundary image is null by the original product-volume theorem.
The cap boundary is null by its already proved full-corner chart law. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal InnerProductSpace
namespace KnotHolonomy.ContractRevision20261110.SourceActualCapGlobalOriginalMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4 ballDefiner)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension
open SourceCapMatchedCollarMetric SourceCornerChartMeasure SourceActualCapEvenlyCovered
open SourceActualCapInteriorCollar SourceActualCapPuncturedCollar SourceActualCapSphereCollar
open SourceFiniteCoverQuotientMeasure SourceCapProjectionMatchingNeighborhood SourceCapPhysicalBoundaryMeasure
open SourceCapMetricBoundaryCoverage SourceCapCoherentNativeMetric SourceCapAmbientNativeMetric
open SourceCapMetricWindow SourceCapBranchMeasure
open SourceActualCapOriginalMeasure SourceOriginalCapBoundaryNull

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPuncturedSphereBallOpen : TopologicalSpace.Opens ClosedBall4 :=
  capPuncturedBallOpen x d ⊓
    ⟨{y | y.val∈(capSphereCollar x d).target},
      (capSphereCollar x d).open_target.preimage continuous_subtype_val⟩

theorem capPuncturedSphereBallOpen_preimage (n : ℕ) :
    capBranchedProjection x d n ⁻¹' (capPuncturedSphereBallOpen x d : Set ClosedBall4)=
      (capPuncturedSphereOpen x d n : Set (CapFilledCarrier x d n)) := by
  ext z
  change ((capBranchedProjection x d n z).val∉sourceCapDivisor x d ∧
    (capBranchedProjection x d n z).val∈(capSphereCollar x d).target) ↔
    (z∈range (capCoverInclusion x d n) ∧
    (capBranchedProjection x d n z).val∈(capSphereCollar x d).target)
  rw [capCoverInclusion_range_eq_projection_complement]
  rfl

theorem capPuncturedCollarBallOpen_norm (y : ClosedBall4)
    (hy : y∈capPuncturedSphereBallOpen x d) :
    y∈capPuncturedCollarBallOpen x d ↔ ‖y.val‖<1 := by
  constructor
  · intro h
    have hi := capInteriorCollar_inside_ball x d ⟨y.val,h.1⟩
    simpa only [mem_ball,dist_zero_right] using hi
  · intro hn
    refine ⟨⟨hy.2,?_⟩,hy.1⟩
    change 0<ballDefiner y.val
    rw [ballDefiner,real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg y.val]

theorem capPuncturedCollarBallOpen_or_boundary (y : ClosedBall4)
    (hy : y∈capPuncturedSphereBallOpen x d) :
    y∈capPuncturedCollarBallOpen x d ∨ ‖y.val‖=1 := by
  by_cases hi : ‖y.val‖<1
  · exact Or.inl ((capPuncturedCollarBallOpen_norm x d y hy).mpr hi)
  · apply Or.inr
    have hle : ‖y.val‖≤1 := by
      simpa only [mem_closedBall,dist_zero_right] using y.property
    exact le_antisymm hle (le_of_not_gt hi)

/-- Removing a proved null remainder does not change even outer measure;
no extra measurability premise is hidden in the boundary removal. -/
theorem measure_eq_of_null_remainder {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (A B N : Set Z) (hAB : A⊆B) (hBA : B⊆A∪N) (hN : μ N=0) :
    μ B=μ A := by
  apply le_antisymm
  · calc
      μ B≤μ (A∪N) := measure_mono hBA
      _≤μ A+μ N := measure_union_le A N
      _=μ A := by rw [hN,add_zero]
  · exact measure_mono hAB

/-- The already matched cap neighborhood projects into the original
sphere-collar target even on its branch locus. -/
theorem capMatchedCollar_projection_target (n : ℕ) (hn : 0<n)
    (z : CapFilledCarrier x d n) (hz : z∈capMatchedCollarOpen x d n hn) :
    (capBranchedProjection x d n z).val∈(capSphereCollar x d).target := by
  rcases hz with hN | hC
  · obtain ⟨i,hi⟩ := (capNativeMetricUnion_mem x d n hn z).mp hN
    obtain ⟨y,hy,rfl⟩ := hi
    rw [capRootMetricWindow_projection x d n hn i.1 i.2 y hy]
    exact (capSphereCollar x d).map_source
      (capRootMetricWindow_boundaryTube_source x d n hn i.1 i.2 y hy).2
  · exact hC.2

theorem capSameMatchingV_sphere_target (n : ℕ) (hn : 0<n)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4)
    (hWU : (W : Set (CapFilledCarrier x d n))⊆capMatchedCollarOpen x d n hn)
    (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W)
    (y : ClosedBall4) (hy : y∈V) : y.val∈(capSphereCollar x d).target := by
  obtain ⟨z,rfl⟩ := capBranchedProjection_surjective x d n y
  exact capMatchedCollar_projection_target x d n hn z (hWU (hVW hy))

variable (n : ℕ) (hn : 0<n) {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCap_normalized_originalS_interior_borel (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
        TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n))
      (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W)
      (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
      (B : Set ClosedBall4) (hB : MeasurableSet B)
      (hBV : B⊆(V : Set ClosedBall4)∩capPuncturedCollarBallOpen x d),
    normalizedCoverMeasure n (capBranchedProjection x d n) σ B=
      S.measure (capExtendedSpherePhysical x d n hn S k '' (capBranchedProjection x d n ⁻¹' B)) := by
  letI := capFilledChartedSpace x d n hn
  intro g σ hσ W V hVW hg B hB hBV
  have he := actualCap_normalized_originalCollar_restrict x d n hn S hS k g σ hσ W V hVW hg
  have h := congrArg (fun μ : Measure ClosedBall4 => μ B) he
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB,inter_eq_left.mpr hBV] at h
  have hi := capOriginalCollarBallMeasure_projection_image x d n hn S k
    (capBranchedProjection x d n ⁻¹' B) (fun z hz => (hBV hz).2)
  rw [image_preimage_eq _ (capBranchedProjection_surjective x d n)] at hi
  exact h.trans hi

/-- The same local law now holds globally on the genuine matched
punctured collar INCLUDING the physical boundary. -/
theorem actualCap_normalized_originalS_borel (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
        TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n))
      (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W)
      (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
      (B : Set ClosedBall4) (hB : MeasurableSet B)
      (hBV : B⊆(V : Set ClosedBall4)∩capPuncturedSphereBallOpen x d),
    normalizedCoverMeasure n (capBranchedProjection x d n) σ B=
      S.measure (capExtendedSpherePhysical x d n hn S k '' (capBranchedProjection x d n ⁻¹' B)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g σ hσ W V hVW hg B hB hBV
  let I : Set ClosedBall4 := B∩capPuncturedCollarBallOpen x d
  have hI : MeasurableSet I := hB.inter (capPuncturedCollarBallOpen x d).isOpen.measurableSet
  have hIV : I⊆(V : Set ClosedBall4)∩capPuncturedCollarBallOpen x d :=
    fun y hy => ⟨(hBV hy.1).1,hy.2⟩
  have hsmall := actualCap_normalized_originalS_interior_borel x d n hn S hS k
    g σ hσ W V hVW hg I hI hIV
  have hνboundary := normalizedCapMeasure_boundary_zero x d n σ
    (capProjectedBoundaryMeasure_zero x d n hn g σ hσ)
  have hν : normalizedCoverMeasure n (capBranchedProjection x d n) σ B=
      normalizedCoverMeasure n (capBranchedProjection x d n) σ I := by
    apply measure_eq_of_null_remainder _ I B {y : ClosedBall4 | ‖y.val‖=1}
      inter_subset_left _ hνboundary
    intro y hy
    rcases capPuncturedCollarBallOpen_or_boundary x d y (hBV hy).2 with hi | hb
    · exact Or.inl ⟨hy,hi⟩
    · exact Or.inr hb
  have hphysical :
      S.measure (capExtendedSpherePhysical x d n hn S k '' (capBranchedProjection x d n ⁻¹' B))=
      S.measure (capExtendedSpherePhysical x d n hn S k '' (capBranchedProjection x d n ⁻¹' I)) := by
    apply measure_eq_of_null_remainder _ _ _
      (capExtendedSpherePhysical x d n hn S k ''
        ((capPuncturedSphereOpen x d n : Set (CapFilledCarrier x d n))∩capProjectedBoundary x d n))
      (image_mono (preimage_mono inter_subset_left)) _
      (originalS_capPuncturedBoundary_image_zero x d n hn S hS k)
    rintro q ⟨z,hz,rfl⟩
    rcases capPuncturedCollarBallOpen_or_boundary x d (capBranchedProjection x d n z)
      (hBV hz).2 with hi | hb
    · exact Or.inl ⟨z,⟨hz,hi⟩,rfl⟩
    · apply Or.inr
      refine ⟨z,⟨?_,hb⟩,rfl⟩
      rw [←capPuncturedSphereBallOpen_preimage x d n]
      exact (hBV hz).2
  exact hν.trans (hsmall.trans hphysical.symm)

/-- The required full matching-set formula on the SAME V. The cap
divisor is removed only from the physical-complement image; its proved
zero mass is retained in ν. The sphere boundary is included. -/
theorem actualCap_normalized_originalS_fullMatching_borel (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
        TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n))
      (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (hWU : (W : Set (CapFilledCarrier x d n))⊆capMatchedCollarOpen x d n hn)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W)
      (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z)
      (B : Set ClosedBall4) (hB : MeasurableSet B) (hBV : B⊆V),
    normalizedCoverMeasure n (capBranchedProjection x d n) σ B=
      S.measure (capExtendedSpherePhysical x d n hn S k ''
        (capBranchedProjection x d n ⁻¹' (B∩capPuncturedBallOpen x d))) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g σ hσ W V hWU hVW hg B hB hBV
  let A : Set ClosedBall4 := B∩capPuncturedBallOpen x d
  have hA : MeasurableSet A := hB.inter (capPuncturedBallOpen x d).isOpen.measurableSet
  have hAV : A⊆(V : Set ClosedBall4)∩capPuncturedSphereBallOpen x d := by
    intro y hy
    exact ⟨hBV hy.1,hy.2,capSameMatchingV_sphere_target x d n hn W V hWU hVW y (hBV hy.1)⟩
  have hnull := normalizedCapMeasure_divisor_zero x d n σ
    (capBranchMeasure_zero x d n hn g σ hσ)
  have hremove : normalizedCoverMeasure n (capBranchedProjection x d n) σ B=
      normalizedCoverMeasure n (capBranchedProjection x d n) σ A := by
    apply measure_eq_of_null_remainder _ A B {y : ClosedBall4 | y.val∈sourceCapDivisor x d}
      inter_subset_left _ hnull
    intro y hy
    by_cases hd : y.val∈sourceCapDivisor x d
    · exact Or.inr hd
    · exact Or.inl ⟨hy,hd⟩
  exact hremove.trans (actualCap_normalized_originalS_borel x d n hn S hS k g σ hσ W V
    hVW hg A hA hAV)

#print axioms actualCap_normalized_originalS_fullMatching_borel
#print axioms actualCap_normalized_originalS_interior_borel
#print axioms actualCap_normalized_originalS_borel
end KnotHolonomy.ContractRevision20261110.SourceActualCapGlobalOriginalMeasure
