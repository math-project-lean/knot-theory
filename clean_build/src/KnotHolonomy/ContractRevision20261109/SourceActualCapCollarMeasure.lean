import KnotHolonomy.ContractRevision20261109.SourceActualCapPuncturedCollar

/-!
A concrete measure on the actual punctured SOURCE cap collar: the original
physical measure restricted to the actual outgoing band, transported by
the proved ordinary collar diffeomorphism.  Thus the measure and its exact
integral transport are constructed from the original Raw data.  Identifying
this local measure with a global cap metric volume or a finite full-cover
quotient measure remains a separate geometric statement.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCollarMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapPuncturedCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)

local instance originalMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance originalBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The subtype measure is exactly the restriction of the same physical
measure, expressed on the actual open outgoing band. -/
def capOriginalBandMeasure : Measure (capOriginalComplementBand x d S.completion) :=
  Measure.comap Subtype.val S.measure

/-- There is no newly assumed measure-preserving map. This measure is the
literal inverse-image transport along the constructed actual diffeomorphism. -/
def capCollarMeasure : Measure (capPuncturedCollarOpen x d) :=
  Measure.map (capPuncturedOriginalDiffeomorph x d S.completion).symm
    (capOriginalBandMeasure x d S)

theorem capOriginalBandMeasure_map :
    Measure.map (Subtype.val : capOriginalComplementBand x d S.completion →
      ASDGeometry.Complement S.completion) (capOriginalBandMeasure x d S)=
      S.measure.restrict (capOriginalComplementBand x d S.completion) := by
  have h : MeasurableEmbedding (Subtype.val : capOriginalComplementBand x d S.completion →
      ASDGeometry.Complement S.completion) :=
    MeasurableEmbedding.subtype_coe (capOriginalComplementBand x d S.completion).isOpen.measurableSet
  change Measure.map _ (Measure.comap _ S.measure)=_
  rw [h.map_comap,Subtype.range_coe]

theorem capCollarMeasure_preserving :
    MeasurePreserving (capPuncturedOriginalDiffeomorph x d S.completion)
      (capCollarMeasure x d S) (capOriginalBandMeasure x d S) := by
  let e := capPuncturedOriginalDiffeomorph x d S.completion
  refine ⟨e.continuous.measurable,?_⟩
  change Measure.map e (Measure.map e.symm (capOriginalBandMeasure x d S))=_
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
  have he : e ∘ e.symm=id := funext (fun y => e.apply_symm_apply y)
  rw [he,Measure.map_id]

theorem capCollarMeasure_original_map :
    Measure.map (fun y : capPuncturedCollarOpen x d =>
      (capPuncturedOriginalDiffeomorph x d S.completion y).val)
      (capCollarMeasure x d S)=
      S.measure.restrict (capOriginalComplementBand x d S.completion) := by
  rw [←capOriginalBandMeasure_map x d S]
  rw [←(capCollarMeasure_preserving x d S).map_eq]
  exact (Measure.map_map measurable_subtype_coe
    (capPuncturedOriginalDiffeomorph x d S.completion).continuous.measurable).symm

theorem capCollarMeasure_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : capOriginalComplementBand x d S.completion → F) :
    ∫ y, f (capPuncturedOriginalDiffeomorph x d S.completion y) ∂capCollarMeasure x d S=
      ∫ q, f q ∂capOriginalBandMeasure x d S :=
  (capCollarMeasure_preserving x d S).integral_comp
    (capPuncturedOriginalDiffeomorph x d S.completion).toHomeomorph.measurableEmbedding f

/-- The real scalar L² comparison uses the SAME actual local measure. -/
theorem capCollarMeasure_l2_norm (f : capOriginalComplementBand x d S.completion → ℝ)
    (hf : AEStronglyMeasurable f (capOriginalBandMeasure x d S)) :
    eLpNorm (f ∘ capPuncturedOriginalDiffeomorph x d S.completion) 2 (capCollarMeasure x d S)=
      eLpNorm f 2 (capOriginalBandMeasure x d S) :=
  eLpNorm_comp_measurePreserving hf (capCollarMeasure_preserving x d S)

#print axioms capOriginalBandMeasure_map
#print axioms capCollarMeasure_preserving
#print axioms capCollarMeasure_original_map
#print axioms capCollarMeasure_l2_norm
end KnotHolonomy.ContractRevision20261109.SourceActualCapCollarMeasure
