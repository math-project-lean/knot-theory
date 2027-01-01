import KnotHolonomy.ContractRevision20261109.SourceCapPhysicalBoundaryMeasure
import KnotHolonomy.ContractRevision20261109.SourceActualEndL2Transport

/-! The same physical image of the cap sphere boundary has zero ORIGINAL
S.measure. It is contained in the literal original outgoing time-2 slice;
the original product-volume theorem supplies zero measure of that slice. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal InnerProductSpace
namespace KnotHolonomy.ContractRevision20261110.SourceOriginalCapBoundaryNull
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier
open SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension SourceCapMetricBoundaryCoverage

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem originalS_outgoing_time_two_zero (hS : S.GeometryConditions) (k : Circle) :
    S.measure (nativeProductEndPoint S.completion true ''
      (Set.univ ×ˢ ({⟨2,by change (0:ℝ)<2;norm_num⟩} : Set Completion.PositiveTime)))=0 := by
  let t2 : Completion.PositiveTime := ⟨2,by change (0:ℝ)<2;norm_num⟩
  let A : Set (NativeEndProduct d.representative true) := univ ×ˢ {t2}
  have hA : MeasurableSet A := MeasurableSet.prod isOpen_univ.measurableSet (measurableSet_singleton t2)
  have hAt : A⊆nativeProductEndTail d.representative true := by
    rintro p ⟨_,hp⟩
    change p.2=t2 at hp
    change 1<p.2.val
    rw [hp]
    norm_num [t2]
  have hi := nativeProductEndPoint_measure_image S.completion n S.metricData hS.metric
    S.measure hS.volume k true A hA hAt
  change S.measure (nativeProductEndPoint S.completion true '' A)=0
  rw [hi]
  have ht : nativeEndTailTimeMeasure {t2}=0 := by
    have he : MeasurableEmbedding (Subtype.val : Completion.PositiveTime → ℝ) :=
      Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
    calc
      nativeEndTailTimeMeasure {t2}=(volume.restrict (Ioi (1:ℝ))) (Subtype.val '' {t2}) :=
        he.comap_apply _ _
      _=0 := by
        rw [image_singleton,Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null inter_subset_left (measure_singleton _)
  change ((KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
    (ASDGeometry.endKnot (K := d.representative) true) (n : ℝ)).prod nativeEndTailTimeMeasure)
      (univ ×ˢ {t2})=0
  rw [Measure.prod_prod,ht,mul_zero]

theorem originalS_capPuncturedBoundary_image_zero (hS : S.GeometryConditions) (k : Circle) :
    S.measure (capExtendedSpherePhysical x d n hn S k ''
      ((capPuncturedSphereOpen x d n : Set (CapFilledCarrier x d n))∩
        capProjectedBoundary x d n))=0 := by
  apply measure_mono_null (t := nativeProductEndPoint S.completion true ''
    (Set.univ ×ˢ ({⟨2,by change (0:ℝ)<2;norm_num⟩} : Set Completion.PositiveTime))) _
      (originalS_outgoing_time_two_zero x d n S hS k)
  rintro q ⟨z,⟨hzC,hzB⟩,rfl⟩
  refine ⟨capExtendedSphereProduct x d n hn k z,⟨mem_univ _,?_⟩,rfl⟩
  apply Subtype.ext
  rw [capExtendedSphereProduct_value x d n hn k ⟨z,hzC⟩,
    capPuncturedSphereProduct_time]
  change ‖(capBranchedProjection x d n z).val‖=1 at hzB
  simp only [ballDefiner,real_inner_self_eq_norm_sq,hzB,one_pow,sub_self,add_zero]

#print axioms originalS_outgoing_time_two_zero
#print axioms originalS_capPuncturedBoundary_image_zero
end KnotHolonomy.ContractRevision20261110.SourceOriginalCapBoundaryNull
