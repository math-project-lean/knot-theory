import KnotHolonomy.ContractRevision20261029.ActualEndSuspensionTensor

/-! Exact physical L2 norm and pairing of the same original end field.
The frame and measure factors are derived by the actual reconstruction
and original product metric. These identities are the value-side bridge
for the original maximal weak equation; they do not identify its operator
or assert Sobolev admission, self-adjointness or Fredholmness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualEndSuspensionPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeEndTranslation NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedOneFormCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndSuspensionL2 ActualEndSuspensionTensor

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The actual finite coordinate reconstruction is additive, including its
same canonical selected anchor. -/
theorem actualEndBorelOneFormCoordinates_add
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (v w : RealForm) :
    actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric side anchor q (v+w) =
      actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric side anchor q v +
      actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric side anchor q w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [actualEndBorelOneFormCoordinates,actualFixedEndOneFormCoordinates,
    actualFixedEndFiberCoordinates,PiLp.toLp_apply,PiLp.add_apply,
    Matrix.mulVec,dotProduct,inner_add_right,mul_add,Finset.sum_add_distrib]

/-- The norm identity and actual additivity give the same real pairing.
No replacement of the physical one-form by a same-norm witness is used. -/
theorem actualEndBorelOneFormCoordinates_inner (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (v w : RealForm) :
    inner ℝ
      (actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric side anchor
        (nativeProductEndPoint S.completion side p) v)
      (actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric side anchor
        (nativeProductEndPoint S.completion side p) w) = inner ℝ v w := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← actualEndBorelOneFormCoordinates_add S]
  simp only [actualEndBorelOneFormCoordinates_norm S hS z₀ side anchor p ht]

/-- Exact L2 norm in the ORIGINAL physical tail measure. -/
theorem actualEndReconstructionCoefficients_eLpNorm (hS : S.GeometryConditions)
    (hnu : 0 < nu) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    eLpNorm (actualEndReconstructionCoefficients S z₀ side anchor w) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) =
      eLpNorm w 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hC := actualEndReconstructionCoefficients_memLp S hS hnu z₀ side anchor w hw
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z₀ side
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  calc
    _ = eLpNorm (actualEndReconstructionCoefficients S z₀ side anchor w ∘
          nativeProductEndPoint S.completion side) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side) :=
      (eLpNorm_comp_measurePreserving hC.aestronglyMeasurable hP).symm
    _ = _ := by
      apply eLpNorm_congr_norm_ae (hC.comp_measurePreserving hP).aestronglyMeasurable
        hw.aestronglyMeasurable
      filter_upwards [ht] with p hp
      rw [Function.comp_apply,actualEndReconstructionCoefficients_atPoint]
      exact actualEndBorelOneFormCoordinates_norm S hS z₀ side anchor p hp (w p)

/-- The physical pairing is the original product pairing for every two
actual values; in particular for the L2 maximal unknown and nonzero source.
The actual open embedding proves the measure transfer. -/
theorem actualEndReconstructionCoefficients_integral_inner (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v w : NativeEndProduct K side → RealForm) :
    (∫ q, inner ℝ (actualEndReconstructionCoefficients S z₀ side anchor v q)
        (actualEndReconstructionCoefficients S z₀ side anchor w q)
      ∂S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) =
      ∫ p, inner ℝ (v p) (w p) ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z₀ side
  have hE := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  rw [← hP.map_eq,hE.integral_map]
  apply integral_congr_ae
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  filter_upwards [ht] with p hp
  rw [actualEndReconstructionCoefficients_atPoint,actualEndReconstructionCoefficients_atPoint]
  exact actualEndBorelOneFormCoordinates_inner S hS z₀ side anchor p hp (v p) (w p)

#print axioms actualEndBorelOneFormCoordinates_inner
#print axioms actualEndReconstructionCoefficients_eLpNorm
#print axioms actualEndReconstructionCoefficients_integral_inner

end KnotHolonomy.ContractRevision20261029.ActualEndSuspensionPairing
end
