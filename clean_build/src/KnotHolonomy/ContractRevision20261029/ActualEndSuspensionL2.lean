import KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates
import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
import KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2

/-! The ORIGINAL boundary L2 field and its entire maximal-pair source are
realized in the actual four-dimensional end, with the original Borel metric
coefficients and original physical volume. Norm preservation is proved for
the actual retained frame and inverse, before transferring L2.

There is no H1/smoothness assumption on either unknown. This supplies the
actual L2 side of the boundary-to-four-dimensional weak-equation bridge;
it does not assert a weak equation, graph equality or Fredholmness.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualEndSuspensionL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeEndTranslation
open NativeProductEndAdjointFrame NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021
open ActualEndBorelOneFormCoordinates ActualProductEndOneFormReadout
open ActualProductEndMeasure ActualProductEndCoordinateChart ActualConeProductSourceL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The original Borel coefficient reconstruction preserves the complete
four-component norm on the actual product tail. -/
theorem actualEndBorelOneFormCoordinates_norm (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (w : RealForm) :
    ‖actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData.metric side anchor
      (nativeProductEndPoint S.completion side p) w‖ = ‖w‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let L := actualOneFormReconstruct S.completion nu z₀ side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht w
  let T : ASDAdjoint.CovariantTensor S.bundle 1 := fun r =>
    if hr : r = q then hr.symm ▸ (ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 4) q) (Fiber S.bundle q) (0 : Fin 1) L) else 0
  have hT : T q = ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 4) q) (Fiber S.bundle q) (0 : Fin 1) L := by simp only [T,dif_pos rfl]
  have he : actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData.metric side anchor q w =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q := by
    rw [actualEndBorelOneFormCoordinates_reconstruct S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData hS.metric side anchor p ht w]
    ext index
    simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,one_smul,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,
      LocalMetricCoordinates.normalizedTensorCoefficient,PiLp.toLp_apply,hT]
    rfl
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hn : ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q‖ ^ 2 =
      ∑ i : Fin 4, ‖oneFormLinear T q (NativeProductEndTangentBasis.actualProductEndFrame
        S.completion nu z₀ side (p.1.val,p.2) hp i)‖ ^ 2 :=
    actualOneForm_revised_norm_sq_productEnd nu S hS T z₀ side (p.1.val,p.2) hp ht
  rw [hn]
  simp only [oneFormLinear_apply,hT,ContinuousMultilinearMap.ofSubsingleton_apply_apply]
  change (∑ i : Fin 4, ‖L (NativeProductEndTangentBasis.actualProductEndFrame
    S.completion nu z₀ side (p.1.val,p.2) hp i)‖ ^ 2) = ‖w‖ ^ 2
  simp only [L,actualOneFormReconstruct_atFrame,LinearIsometryEquiv.norm_map]
  simpa only [real_inner_self_eq_norm_sq] using (PiLp.inner_apply (𝕜 := ℝ) w w).symm

/-- Physical end coefficient reconstruction uses the actual inverse end
parameter and the existing canonical Borel selector. -/
def actualEndReconstructionCoefficients (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (q : ASDGeometry.Complement S.completion) :
    EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) :=
  actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
    ASDDomains.coefficientBasis S.metricData.metric side anchor q
    (w (nativeProductEndParameter S.completion side anchor q))

theorem actualEndReconstructionCoefficients_atPoint (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) :
    actualEndReconstructionCoefficients S z₀ side anchor w
      (nativeProductEndPoint S.completion side p) =
      actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric side anchor
        (nativeProductEndPoint S.completion side p) (w p) := by
  simp only [actualEndReconstructionCoefficients,nativeProductEndParameter_point]

/-- Every original L2 end value has L2 coefficients in the SAME actual
physical measure. The geometry proves both the norm and measure transfer. -/
theorem actualEndReconstructionCoefficients_memLp
    (hS : S.GeometryConditions) (hnu : 0 < nu) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    MemLp (actualEndReconstructionCoefficients S z₀ side anchor w) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) := by
  let P := nativeProductEndPoint S.completion side
  let eta := nativeProductEndTailMeasure K (nu : ℝ) side
  let point : NativeEndProduct K side → ActualEndBase S.completion side := fun p =>
    ⟨P p,⟨(p.1.val,p.2),rfl⟩⟩
  have hm : Measurable point :=
    (nativeProductEndPoint_contMDiff S.completion side).continuous.measurable.subtype_mk
  have hf := actualEndBorelOneFormCoordinates_comp_aestronglyMeasurable
    S.completion nu z₀ S.bundle S.adjoint ASDDomains.coefficientBasis S.metricData.metric
      eta (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu)) side anchor point hm w hw.aestronglyMeasurable
  have ht : ∀ᵐ p ∂eta, p ∈ nativeProductEndTail K side := by
    dsimp only [eta]
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  have hcomp : MemLp (actualEndReconstructionCoefficients S z₀ side anchor w ∘ P) 2 eta := by
    have he : (actualEndReconstructionCoefficients S z₀ side anchor w ∘ P) =
        (fun p => actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
          ASDDomains.coefficientBasis S.metricData.metric side anchor (P p) (w p)) :=
      funext (actualEndReconstructionCoefficients_atPoint S z₀ side anchor w)
    rw [he]
    apply hw.of_le hf
    filter_upwards [ht] with p hp
    exact (actualEndBorelOneFormCoordinates_norm S hS z₀ side anchor p hp (w p)).le
  have hP := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z₀ side
  rw [← hmp.map_eq]
  exact hP.memLp_map_measure_iff.mpr hcomp

/-- Actual inclusion of the retained positive end time, with its exact
t>1 restriction. This is used only to transfer the same original L2 fields. -/
theorem actualEndTailProduct_timeInclusion_measurePreserving (side : Bool) :
    MeasurePreserving (fun p : NativeEndProduct K side => (p.1,p.2.val))
      (nativeProductEndTailMeasure K (nu : ℝ) side)
      ((KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
        (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
          ((volume : Measure ℝ).restrict (Ioi 1))) := by
  exact (MeasurePreserving.id _).prod
    (show MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) from
        ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩)

/-- The original rough boundary field, multiplied by the same compact
time cutoff, has actual ORIGINAL physical L2 coefficients. -/
theorem actualBoundarySuspension_physical_memLp
    (hS : S.GeometryConditions) (hnu : 0 < nu) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 (volume : Measure ℝ)) :
    MemLp (actualEndReconstructionCoefficients S z₀ side anchor
      (fun p => chi p.2.val • v p.1)) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) := by
  apply actualEndReconstructionCoefficients_memLp S hS hnu z₀ side anchor
  have hv := actualConeProductField_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hnu) v chi hchi
  have hr := hv.mono_measure (Measure.prod_mono (le_refl _)
    (Measure.restrict_le_self (s := Ioi (1 : ℝ))))
  exact hr.comp_measurePreserving
    (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)

/-- The same maximal pair's full source chi' u + sigma chi w, including
its scalar component, is admitted to the actual physical L2 carrier. -/
theorem actualBoundarySuspensionSource_physical_memLp
    (hS : S.GeometryConditions) (hnu : 0 < nu) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (v w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi) (sigma : ℝ) :
    MemLp (actualEndReconstructionCoefficients S z₀ side anchor
      (fun p : NativeEndProduct K side =>
        actualConeProductSource (ASDGeometry.endKnot (K := K) side) v w chi chiTime sigma
          (p.1,p.2.val))) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) := by
  apply actualEndReconstructionCoefficients_memLp S hS hnu z₀ side anchor
  have hv := actualConeProductSource_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hnu) v w chi chiTime hchi hchiTime hcchi sigma
  have hr := hv.mono_measure (Measure.prod_mono (le_refl _)
    (Measure.restrict_le_self (s := Ioi (1 : ℝ))))
  exact hr.comp_measurePreserving
    (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)

#print axioms actualEndBorelOneFormCoordinates_norm
#print axioms actualEndReconstructionCoefficients_memLp
#print axioms actualBoundarySuspension_physical_memLp
#print axioms actualBoundarySuspensionSource_physical_memLp

end KnotHolonomy.ContractRevision20261029.ActualEndSuspensionL2
end
