import KnotHolonomy.ContractRevision20261110.FiniteCoverLocalMeasure
import KnotHolonomy.ContractRevision20261109.SourceActualCapLocalMeasureEquality
import KnotHolonomy.ContractRevision20261109.SourceActualCapCollarMeasure
import KnotHolonomy.ContractRevision20261109.SourceActualCapEvenlyCovered

/-! The same normalized cap measure matches the original S.measure on
its actual punctured interior collar. The comparison measure below is
only the existing capCollarMeasure expressed in the original closed ball;
its physical image is proved equal to the unchanged original measure.
The matching W,V, metric, measure and collar map are never reselected. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapCyclicFibers
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension
open SourceCapMatchedCollarMetric SourceCornerChartMeasure SourceCapPhysicalSheetInjection
open SourceActualCapLocalMeasureEquality SourceActualCapEvenlyCovered SourceFiniteCoverQuotientMeasure
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar SourceActualCapPuncturedCollar
open SourceActualCapCollarMeasure SourceActualCapSphereCollar
open FiniteCoverLocalMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The already constructed ordinary collar, in the SAME closed ball. -/
def capPuncturedCollarBallOpen : TopologicalSpace.Opens ClosedBall4 :=
  ⟨{y | y.val∈capPuncturedCollarOpen x d},
    (capPuncturedCollarOpen x d).isOpen.preimage continuous_subtype_val⟩

def capPuncturedCollarInclusion (y : capPuncturedCollarOpen x d) : ClosedBall4 :=
  ⟨y.val,Metric.ball_subset_closedBall (capInteriorCollar_inside_ball x d ⟨y.val,y.property.1⟩)⟩

theorem capPuncturedCollarInclusion_measurableEmbedding :
    MeasurableEmbedding (capPuncturedCollarInclusion x d) := by
  let e : (capPuncturedCollarOpen x d) ≃ₜ (capPuncturedCollarBallOpen x d) :=
    { toFun := fun y => ⟨capPuncturedCollarInclusion x d y,y.property⟩
      invFun := fun y => ⟨y.val.val,y.property⟩
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun y => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (capPuncturedCollarBallOpen x d).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comp
    e.measurableEmbedding

theorem capPuncturedCollarInclusion_range :
    range (capPuncturedCollarInclusion x d)=(capPuncturedCollarBallOpen x d : Set ClosedBall4) := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  · intro hy
    exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩

variable (n : ℕ) (hn : 0<n) {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- This is the existing original physical collar measure in ball
coordinates, with no independent geometric or measure choice. -/
def capOriginalCollarBallMeasure : Measure ClosedBall4 :=
  Measure.map (capPuncturedCollarInclusion x d) (capCollarMeasure x d S)

theorem capCollarMeasure_physical_image (A : Set (capPuncturedCollarOpen x d)) :
    capCollarMeasure x d S A=S.measure
      ((fun y : capPuncturedCollarOpen x d =>
        (capPuncturedOriginalDiffeomorph x d S.completion y).val) '' A) := by
  let e := capPuncturedOriginalDiffeomorph x d S.completion
  have hs : MeasurableEmbedding (Subtype.val : capOriginalComplementBand x d S.completion →
      ASDGeometry.Complement S.completion) := MeasurableEmbedding.subtype_coe
        (capOriginalComplementBand x d S.completion).isOpen.measurableSet
  have he : e.symm ⁻¹' A=e '' A := by
    ext z
    constructor
    · intro hz;exact ⟨e.symm z,hz,e.apply_symm_apply z⟩
    · rintro ⟨z,hz,rfl⟩
      change e.symm (e z)∈A
      rw [Diffeomorph.symm_apply_apply]
      exact hz
  change Measure.map e.symm (capOriginalBandMeasure x d S) A=_
  have hm := e.symm.toHomeomorph.measurableEmbedding.map_apply (capOriginalBandMeasure x d S) A
  change Measure.map e.symm (capOriginalBandMeasure x d S) A=capOriginalBandMeasure x d S (e.symm ⁻¹' A) at hm
  rw [hm,he]
  change Measure.comap Subtype.val S.measure (e '' A)=_
  calc
    Measure.comap Subtype.val S.measure (e '' A)=S.measure (Subtype.val '' (e '' A)) :=
      hs.comap_apply S.measure (e '' A)
    _=_ := by rw [←image_comp];rfl

theorem capExtendedSpherePhysical_eq_original (k : Circle)
    (z : CapFilledCarrier x d n) (y : capPuncturedCollarOpen x d)
    (hzy : capBranchedProjection x d n z=capPuncturedCollarInclusion x d y) :
    capExtendedSpherePhysical x d n hn S k z=
      (capPuncturedOriginalDiffeomorph x d S.completion y).val := by
  have hv : (capBranchedProjection x d n z).val=y.val := congrArg Subtype.val hzy
  have hc : z∈range (capCoverInclusion x d n) := by
    rw [capCoverInclusion_range_eq_projection_complement]
    change (capBranchedProjection x d n z).val∉sourceCapDivisor x d
    rw [hv]
    exact y.property.2
  have hz : z∈capPuncturedSphereOpen x d n := ⟨hc,by
    change (capBranchedProjection x d n z).val∈(capSphereCollar x d).target
    rw [hv]
    exact y.property.1.1⟩
  rw [capExtendedSpherePhysical_value x d n hn S k ⟨z,hz⟩]
  apply Subtype.ext
  change ASDGeometry.openEndMap (d := d.disk) true
    (((capSphereCollar x d).symm (capBranchedProjection x d n z).val).1,
      ⟨2+((capSphereCollar x d).symm (capBranchedProjection x d n z).val).2,_⟩)=
    ASDGeometry.openEndMap (d := d.disk) true
    (((capSphereCollar x d).symm y.val).1,⟨2+((capSphereCollar x d).symm y.val).2,_⟩)
  simp only [hv]

/-- Equality of the actual physical images; all sets are permitted here
because both original collar transports are measurable embeddings. -/
theorem capOriginalCollarBallMeasure_projection_image (k : Circle)
    (A : Set (CapFilledCarrier x d n))
    (hA : ∀ z∈A,capBranchedProjection x d n z∈capPuncturedCollarBallOpen x d) :
    capOriginalCollarBallMeasure x d n S (capBranchedProjection x d n '' A)=
      S.measure (capExtendedSpherePhysical x d n hn S k '' A) := by
  rw [capOriginalCollarBallMeasure,
    (capPuncturedCollarInclusion_measurableEmbedding x d).map_apply,
    capCollarMeasure_physical_image]
  congr 1
  ext q
  constructor
  · rintro ⟨y,⟨z,hz,hzy⟩,rfl⟩
    exact ⟨z,hz,capExtendedSpherePhysical_eq_original x d n hn S k z y hzy⟩
  · rintro ⟨z,hz,rfl⟩
    let y : capPuncturedCollarOpen x d := ⟨(capBranchedProjection x d n z).val,hA z hz⟩
    have hzy : capBranchedProjection x d n z=capPuncturedCollarInclusion x d y := Subtype.ext rfl
    exact ⟨y,⟨z,hz,hzy⟩,(capExtendedSpherePhysical_eq_original x d n hn S k z y hzy).symm⟩

/-- The original local Borel law and exact finite degree supply equality
on the entire SAME matching collar, even across infinitely many charts. -/
theorem actualCap_normalized_originalCollar_restrict (hS : S.GeometryConditions) (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∀ (g : ∀ z:CapFilledCarrier x d n,TangentSpace (𝓡∂ 4) z →L[ℝ]
        TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n))
      (hσ : ∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W)
      (hg : ∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z),
    (normalizedCoverMeasure n (capBranchedProjection x d n) σ).restrict
      ((V : Set ClosedBall4)∩capPuncturedCollarBallOpen x d)=
    (capOriginalCollarBallMeasure x d n S).restrict
      ((V : Set ClosedBall4)∩capPuncturedCollarBallOpen x d) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g σ hσ W V hVW hg
  let D : Set ClosedBall4 := (V : Set ClosedBall4)∩capPuncturedCollarBallOpen x d
  have hD : IsOpen D := V.isOpen.inter (capPuncturedCollarBallOpen x d).isOpen
  apply normalizedCoverMeasure_restrict_eq n hn (capBranchedProjection x d n)
    (capBranchedProjection_continuous x d n) σ (capOriginalCollarBallMeasure x d n S) D hD
  · intro y hy
    let a : SourceCapComplement x d := ⟨y,hy.2.2⟩
    exact ⟨capCyclicCoverProjection x d n ⁻¹' {a},inferInstance,
      capCyclicFiber_finite x d n hn a,capBranchedProjection_isEvenlyCovered x d n a,
      capCyclicFiber_card x d n hn a⟩
  · intro z hz
    have hzW : z∈W := hVW hz.1
    have hzC : z∈capPuncturedSphereOpen x d n := by
      refine ⟨?_,hz.2.1.1⟩
      rw [capCoverInclusion_range_eq_projection_complement]
      exact hz.2.2
    have hzI : ‖(capBranchedProjection x d n z).val‖<1 := by
      have h := capInteriorCollar_inside_ball x d
        ⟨(capBranchedProjection x d n z).val,hz.2.1⟩
      simpa only [Metric.mem_ball,dist_zero_right] using h
    obtain ⟨U,hzU,hUW,hinj,hvol⟩ :=
      exists_actualCap_originalS_volume_neighborhood x d n hn S hS k g σ hσ W hg z hzW hzC hzI
    refine ⟨(U : Set (CapFilledCarrier x d n))∩capBranchedProjection x d n ⁻¹' D,
      U.isOpen.inter (hD.preimage (capBranchedProjection_continuous x d n)),⟨hzU,hz⟩,?_⟩
    intro A hA hAU
    exact (hvol A hA (fun z hz => (hAU hz).1)).symm.trans
      (capOriginalCollarBallMeasure_projection_image x d n hn S k A
        (fun z hz => (hAU hz).2.2)).symm

#print axioms capCollarMeasure_physical_image
#print axioms capExtendedSpherePhysical_eq_original
#print axioms capOriginalCollarBallMeasure_projection_image
#print axioms actualCap_normalized_originalCollar_restrict
end KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalMeasure
