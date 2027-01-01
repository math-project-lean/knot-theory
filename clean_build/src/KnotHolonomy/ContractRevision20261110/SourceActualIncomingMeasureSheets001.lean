import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricPhysical001

/-!
Actual physical local sheets and image-measure readback on the SAME incoming
collar.  These supply local-set inputs for the actual global metric's volume
law; no measure, metric, covering, or Input hypothesis is supplied here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMeasureSheets001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingCoverDerivative001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricPhysical001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hnu : 0 < nu)

theorem incomingMetricPhysicalTotal_eq_implies_cover_eq
    (p q : incomingCapBall)
    (hp : p ∈ incomingOriginalMeasureCollarOpen x d)
    (hq : q ∈ incomingOriginalMeasureCollarOpen x d)
    (he : incomingMetricPhysicalTotal x d S p = incomingMetricPhysicalTotal x d S q) :
    incomingNativeCover nu p.val = incomingNativeCover nu q.val := by
  have hpS := incomingOriginalMeasureCollar_source x d S.completion
    (incomingMetricCoveredProjection x d nu ⟨p, hp⟩)
  have hqS := incomingOriginalMeasureCollar_source x d S.completion
    (incomingMetricCoveredProjection x d nu ⟨q, hq⟩)
  have he' : actualIncomingOverlap x d S.completion (incomingNativeBallMap nu p) =
      actualIncomingOverlap x d S.completion (incomingNativeBallMap nu q) :=
    Subtype.ext ((incomingMetricPhysicalTotal_readback x d S p hp).symm.trans
      ((congrArg Subtype.val he).trans (incomingMetricPhysicalTotal_readback x d S q hq)))
  exact congrArg Subtype.val ((actualIncomingOverlap x d S.completion).injOn hpS hqS he')

include hnu in
theorem exists_incomingMetricPhysicalTotal_injective_neighborhood
    (p : incomingCapBall) (hp : p ∈ incomingOriginalMeasureCollarOpen x d) :
    ∃ U : TopologicalSpace.Opens incomingCapBall, p ∈ U ∧
      (U : Set incomingCapBall) ⊆ incomingOriginalMeasureCollarOpen x d ∧
      InjOn (incomingMetricPhysicalTotal x d S) U := by
  obtain ⟨e, he, hpE, _, _, _⟩ := incomingNativeCover_exists_localInverse nu hnu p.val
    (incomingMetricCollar_normal_ne_zero x d ⟨p, hp⟩)
  let U : TopologicalSpace.Opens incomingCapBall :=
    incomingOriginalMeasureCollarOpen x d ⊓
      ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val⟩
  refine ⟨U, ⟨hp, hpE⟩, fun _ h => h.1, ?_⟩
  intro y hy z hz hyz
  apply Subtype.ext
  apply e.injOn hy.2 hz.2
  exact (he y.val).trans
    ((incomingMetricPhysicalTotal_eq_implies_cover_eq x d S y z hy.1 hz.1 hyz).trans
      (he z.val).symm)

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (incomingOriginalMeasureCollarOpen x d) := borel _
local instance : BorelSpace (incomingOriginalMeasureCollarOpen x d) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem incomingOriginalCollarBallMeasure_apply (A : Set incomingCapBall) :
    incomingOriginalCollarBallMeasure x d S A =
      S.measure (incomingOriginalMeasurePoint x d S.completion ''
        ((Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) ⁻¹' A)) := by
  have hi : IsOpenEmbedding
      (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) :=
    (incomingOriginalMeasureCollarOpen x d).isOpen.isOpenEmbedding_subtypeVal
  have hm : MeasurableEmbedding
      (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) :=
    hi.measurableEmbedding
  rw [incomingOriginalCollarBallMeasure, hm.map_apply]
  exact incomingOriginalCollarMeasure_physical_image x d S _

theorem incomingOriginalCollarBallMeasure_physical_cover_image
    (A : Set incomingCapBall) (hA : A ⊆ incomingOriginalMeasureCollarOpen x d) :
    incomingOriginalCollarBallMeasure x d S (incomingNativeBallMap nu '' A) =
      S.measure (incomingMetricPhysicalTotal x d S '' A) := by
  let B : Set (incomingOriginalMeasureCollarOpen x d) := Subtype.val ⁻¹' A
  have hB : Subtype.val '' B = A := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hy
      exact ⟨⟨y, hA hy⟩, hy, rfl⟩
  have hproj : Subtype.val '' (incomingMetricCoveredProjection x d nu '' B) =
      incomingNativeBallMap nu '' A := by
    calc
      _ = (fun q : incomingOriginalMeasureCollarOpen x d => incomingNativeBallMap nu q.val) '' B := by
        rw [Set.image_image]
        rfl
      _ = incomingNativeBallMap nu '' (Subtype.val '' B) := (Set.image_image _ _ _).symm
      _ = _ := by rw [hB]
  have hphysical : incomingOriginalMeasurePoint x d S.completion ''
      (incomingMetricCoveredProjection x d nu '' B) = incomingMetricPhysicalTotal x d S '' A := by
    calc
      _ = (fun q : incomingOriginalMeasureCollarOpen x d => incomingMetricPhysicalTotal x d S q.val) '' B := by
        rw [Set.image_image]
        congr 1
        funext q
        exact (incomingMetricPhysicalTotal_on x d S q).symm
      _ = incomingMetricPhysicalTotal x d S '' (Subtype.val '' B) := (Set.image_image _ _ _).symm
      _ = _ := by rw [hB]
  have h := incomingOriginalCollarBallMeasure_image x d S
    (incomingMetricCoveredProjection x d nu '' B)
  rwa [hproj, hphysical] at h

theorem incomingOriginalCollarBallMeasure_divisor_zero :
    incomingOriginalCollarBallMeasure x d S incomingCapDivisor = 0 := by
  have hi : IsOpenEmbedding
      (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) :=
    (incomingOriginalMeasureCollarOpen x d).isOpen.isOpenEmbedding_subtypeVal
  have hm : MeasurableEmbedding
      (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) :=
    hi.measurableEmbedding
  rw [incomingOriginalCollarBallMeasure, hm.map_apply]
  have hpre : (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) ⁻¹'
      incomingCapDivisor = ∅ := by
    ext q
    exact iff_false_intro q.property.2
  rw [hpre, measure_empty]

#print axioms exists_incomingMetricPhysicalTotal_injective_neighborhood
#print axioms incomingOriginalCollarBallMeasure_apply
#print axioms incomingOriginalCollarBallMeasure_physical_cover_image
#print axioms incomingOriginalCollarBallMeasure_divisor_zero
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMeasureSheets001
