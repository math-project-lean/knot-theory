import P043CollarMeasurePullbackTools
import P015OutgoingPhysicalCollarMeasure

/-! The literal original clock t=2+s on a finite positive collar slice,
and the exact unweighted Lebesgue factor pulled from the original end. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCollarSliceTime
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open P043CollarMeasurePullbackTools

def shiftedTime (epsilon : ℝ) (t : outgoingSmallTime epsilon) : Completion.PositiveTime :=
  ⟨2+t.val,by have ht := t.property.1; change 0<2+t.val; linarith⟩

theorem shiftedTime_gt_one (epsilon : ℝ) (t : outgoingSmallTime epsilon) :
    1<(shiftedTime epsilon t).val := by
  have ht := t.property.1
  change 1<2+t.val
  linarith

theorem shiftedReal_isOpenEmbedding (epsilon : ℝ) :
    IsOpenEmbedding (fun t : outgoingSmallTime epsilon => 2+t.val) :=
  (Homeomorph.addLeft (2:ℝ)).isOpenEmbedding.comp
    (outgoingSmallTime epsilon).isOpen.isOpenEmbedding_subtypeVal

theorem shiftedTime_isOpenEmbedding (epsilon : ℝ) :
    IsOpenEmbedding (shiftedTime epsilon) :=
  IsOpenEmbedding.of_comp (shiftedTime epsilon)
    Completion.PositiveTime.isOpen.isOpenEmbedding_subtypeVal
    (shiftedReal_isOpenEmbedding epsilon)

theorem translation_comap :
    Measure.comap (fun t : ℝ=>2+t) volume=(volume:Measure ℝ) := by
  have h := (Homeomorph.addLeft (2:ℝ)).measurableEmbedding.comap_map (volume:Measure ℝ)
  change Measure.comap (fun t : ℝ=>2+t)
    (Measure.map (fun t : ℝ=>2+t) volume)=volume at h
  rw [map_add_left_eq_self] at h
  exact h

theorem shiftedTime_comap (epsilon : ℝ) :
    Measure.comap (shiftedTime epsilon) nativeEndTailTimeMeasure=
      outgoingAcceptedRawTimeMeasure epsilon := by
  have he := (shiftedTime_isOpenEmbedding epsilon).measurableEmbedding
  have hv := MeasurableEmbedding.subtype_coe Completion.PositiveTime.isOpen.measurableSet
  have hr := (shiftedReal_isOpenEmbedding epsilon).measurableEmbedding
  have hi := MeasurableEmbedding.subtype_coe (outgoingSmallTime epsilon).isOpen.measurableSet
  have ht := (Homeomorph.addLeft (2:ℝ)).measurableEmbedding
  calc
    _ = Measure.comap (fun t : outgoingSmallTime epsilon =>2+t.val)
        ((volume:Measure ℝ).restrict (Ioi 1)) :=
      Measure.comap_comap (fun s hs=>he.measurableSet_image.mpr hs)
        hv.injective (fun s hs=>hv.measurableSet_image.mpr hs) _
    _ = Measure.comap (fun t : outgoingSmallTime epsilon =>2+t.val) volume :=
      comap_restrict_of_range _ hr _ (Ioi 1) (by
        rintro _ ⟨t,rfl⟩
        exact shiftedTime_gt_one epsilon t)
    _ = Measure.comap (Subtype.val : outgoingSmallTime epsilon → ℝ)
        (Measure.comap (fun t : ℝ=>2+t) volume) :=
      (Measure.comap_comap (fun s hs=>hi.measurableSet_image.mpr hs)
        ht.injective (fun s hs=>ht.measurableSet_image.mpr hs) (volume:Measure ℝ)).symm
    _ = _ := by rw [translation_comap]; rfl

theorem raw_time_mass (epsilon : ℝ) :
    outgoingAcceptedRawTimeMeasure epsilon univ=ENNReal.ofReal epsilon := by
  have he := MeasurableEmbedding.subtype_coe (outgoingSmallTime epsilon).isOpen.measurableSet
  change Measure.comap (Subtype.val : outgoingSmallTime epsilon → ℝ) volume univ=_
  calc
    _ = volume ((Subtype.val : outgoingSmallTime epsilon → ℝ) '' univ) :=
      he.comap_apply (volume:Measure ℝ) univ
    _ = volume (Ioo (0:ℝ) epsilon) := by rw [Set.image_univ,Subtype.range_coe]; rfl
    _ = _ := by rw [Real.volume_Ioo,sub_zero]

#print axioms shiftedTime_comap
#print axioms raw_time_mass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCollarSliceTime

