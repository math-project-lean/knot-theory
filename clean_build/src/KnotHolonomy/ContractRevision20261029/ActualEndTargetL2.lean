import KnotHolonomy.ContractRevision20261029.ActualEndBorelTargetCoordinates
import KnotHolonomy.ContractRevision20261029.ActualEndSuspensionL2

/-! Actual physical L2 realization of the scalar/selfdual product-end source.
Both NEW coefficient functions are the same original inverse, with its exact
ordered tensor norm. Their measurable construction and physical volume are
proved suppliers. The whole original chi' u + sigma chi w source is retained.
No weak derivative, H1, Fredholm or maximal-domain conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualEndTargetL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndInverse NativeProductEndAdjointFrame NativeProductEndTangentBasis
open NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021
open LocalMetricCoordinates ActualEndBorelOneFormCoordinates
open ActualProductEndMeasure ActualProductEndCoordinateChart ActualConeProductSourceL2
open ActualProductEndTargetNormalization
open ActualProductEndTargetInverse ActualEndBorelTargetCoordinates ActualEndSuspensionL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualEndBorelScalarTargetCoordinates_norm_sq (side : Bool)
    (p : NativeEndProduct K side) (w : RealForm) :
    ‖actualEndBorelScalarTargetCoordinates S.completion S.bundle S.adjoint
      ASDDomains.coefficientBasis side (nativeProductEndPoint S.completion side p) w‖ ^ 2 =
        ‖w 0‖ ^ 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualEndBorelScalarTargetCoordinates_reconstruct,EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.toLp_apply,Fintype.sum_prod_type,Fintype.sum_unique]
  simp only [KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFiberCoefficient]
  rw [normalizedFiberCoefficient_norm_sq]
  exact congrArg (fun t : ℝ => t ^ 2)
    ((nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)).symm.norm_map (w 0))

theorem actualEndBorelTwoFormTargetCoordinates_norm_sq (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (w : RealForm) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    ‖actualEndBorelTwoFormTargetCoordinates S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData.metric side anchor
      (nativeProductEndPoint S.completion side p) w‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖actualProductEndSelfDualFromElectric S.completion nu z₀ side (p.1.val,p.2) hp
          S.bundle S.metricData hS.metric ht w
          ![actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp i,
            actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp j]‖ ^ 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  classical
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let F := actualProductEndSelfDualFromElectric S.completion nu z₀ side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht w
  let T : ASDClosedGraph.TwoForm S.bundle := fun r => if hr : r = q then hr.symm ▸ F else 0
  have hT : T q = F := by simp only [T,dif_pos rfl]
  have he : actualEndBorelTwoFormTargetCoordinates S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData.metric side anchor q w =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (fun r => (T r).toContinuousMultilinearMap) q := by
    rw [actualEndBorelTwoFormTargetCoordinates_reconstruct S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData hS.metric side anchor p ht w]
    simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,one_smul,hT]
    rfl
  rw [he]
  have hn : ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (T r).toContinuousMultilinearMap) q‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖T q ![actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp i,
          actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp j]‖ ^ 2 :=
    actualTwoForm_revised_norm_sq_productEnd nu S hS T z₀ side (p.1.val,p.2) hp ht
  rw [hT] at hn
  exact hn

/-- Exact scalar plus ordered two-tensor norm of the original inverse. -/
theorem actualEndBorelTarget_norm_sq (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (w : RealForm) :
    ‖actualEndBorelScalarTargetCoordinates S.completion S.bundle S.adjoint
      ASDDomains.coefficientBasis side (nativeProductEndPoint S.completion side p) w‖ ^ 2 +
    ‖actualEndBorelTwoFormTargetCoordinates S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData.metric side anchor
      (nativeProductEndPoint S.completion side p) w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [actualEndBorelScalarTargetCoordinates_norm_sq,
    actualEndBorelTwoFormTargetCoordinates_norm_sq S hS z₀ side anchor p ht]
  simpa only [LinearIsometryEquiv.norm_map] using
    actualProductEndTargetInverse_norm_sq S.completion nu z₀ side (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
      S.bundle S.metricData hS.metric ht w

private theorem actualEndBorelField_memLp {k : ℕ}
    (hS : S.GeometryConditions) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (f : ASDGeometry.Complement S.completion → RealForm →
      EuclideanSpace ℝ ((Fin k → Fin 4) × Fin ASDDomains.coefficientDimension))
    (hf : Measurable (fun z : ActualEndBase S.completion side × RealForm => f z.1.val z.2))
    (hn : ∀ (p : NativeEndProduct K side), 1 < p.2.val → ∀ w : RealForm,
      ‖f (nativeProductEndPoint S.completion side p) w‖ ≤ ‖w‖)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    MemLp (fun q => f q (w (nativeProductEndParameter S.completion side anchor q))) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) := by
  let P := nativeProductEndPoint S.completion side
  let eta := nativeProductEndTailMeasure K (nu : ℝ) side
  let point : NativeEndProduct K side → ActualEndBase S.completion side := fun p =>
    ⟨P p,⟨(p.1.val,p.2),rfl⟩⟩
  have hm : Measurable point :=
    (nativeProductEndPoint_contMDiff S.completion side).continuous.measurable.subtype_mk
  have hmeas : AEStronglyMeasurable (fun p => f (P p) (w p)) eta :=
    (hf.comp_aemeasurable (hm.aemeasurable.prodMk hw.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have ht : ∀ᵐ p ∂eta, p ∈ nativeProductEndTail K side := by
    dsimp only [eta]
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  have hcomp : MemLp ((fun q => f q (w (nativeProductEndParameter S.completion side anchor q))) ∘ P) 2 eta := by
    have he : ((fun q => f q (w (nativeProductEndParameter S.completion side anchor q))) ∘ P) =
        fun p => f (P p) (w p) := by
      funext p
      simp only [Function.comp_apply,P,nativeProductEndParameter_point]
    rw [he]
    apply hw.of_le hmeas
    filter_upwards [ht] with p hp
    exact hn p hp (w p)
  have hP := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z₀ side
  rw [← hmp.map_eq]
  exact hP.memLp_map_measure_iff.mpr hcomp

def actualEndScalarTargetCoefficients (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (q : ASDGeometry.Complement S.completion) :
    EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension) :=
  actualEndBorelScalarTargetCoordinates S.completion S.bundle S.adjoint ASDDomains.coefficientBasis
    side q (w (nativeProductEndParameter S.completion side anchor q))

def actualEndTwoFormTargetCoefficients (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (q : ASDGeometry.Complement S.completion) :
    EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin ASDDomains.coefficientDimension) :=
  actualEndBorelTwoFormTargetCoordinates S.completion nu z₀ S.bundle S.adjoint
    ASDDomains.coefficientBasis S.metricData.metric side anchor q
    (w (nativeProductEndParameter S.completion side anchor q))

/-- Both true physical target coefficient functions are L2 in original volume. -/
theorem actualEndTargetCoefficients_memLp (hS : S.GeometryConditions) (hnu : 0 < nu)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    MemLp (actualEndScalarTargetCoefficients S side anchor w) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) ∧
    MemLp (actualEndTwoFormTargetCoefficients S z₀ side anchor w) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) := by
  constructor
  · apply actualEndBorelField_memLp S hS z₀ side anchor _
      (actualEndBorelScalarTargetCoordinates_joint_measurable S.completion S.bundle S.adjoint
        ASDDomains.coefficientBasis side) _ w hw
    intro p ht v
    have h := actualEndBorelTarget_norm_sq S hS z₀ side anchor p ht v
    have hnonneg := sq_nonneg ‖actualEndBorelTwoFormTargetCoordinates S.completion nu z₀
      S.bundle S.adjoint ASDDomains.coefficientBasis S.metricData.metric side anchor
      (nativeProductEndPoint S.completion side p) v‖
    nlinarith [norm_nonneg v]
  · apply actualEndBorelField_memLp S hS z₀ side anchor _
      (actualEndBorelTwoFormTargetCoordinates_joint_measurable S.completion nu z₀ S.bundle S.adjoint
        ASDDomains.coefficientBasis S.metricData.metric
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu)) side anchor) _ w hw
    intro p ht v
    have h := actualEndBorelTarget_norm_sq S hS z₀ side anchor p ht v
    have hnonneg := sq_nonneg ‖actualEndBorelScalarTargetCoordinates S.completion
      S.bundle S.adjoint ASDDomains.coefficientBasis side (nativeProductEndPoint S.completion side p) v‖
    nlinarith [norm_nonneg v]

/-- SAME arbitrary original maximal-pair source, in the actual scalar+selfdual target. -/
theorem actualBoundarySuspensionSource_scalarSelfDual_memLp
    (hS : S.GeometryConditions) (hnu : 0 < nu) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (v w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi) (sigma : ℝ) :
    let source := fun p : NativeEndProduct K side =>
      actualConeProductSource (ASDGeometry.endKnot (K := K) side) v w chi chiTime sigma (p.1,p.2.val)
    MemLp (actualEndScalarTargetCoefficients S side anchor source) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) ∧
    MemLp (actualEndTwoFormTargetCoefficients S z₀ side anchor source) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) := by
  apply actualEndTargetCoefficients_memLp S hS hnu z₀ side anchor
  have hv := actualConeProductSource_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hnu) v w chi chiTime hchi hchiTime hcchi sigma
  have hr := hv.mono_measure (Measure.prod_mono (le_refl _)
    (Measure.restrict_le_self (s := Ioi (1 : ℝ))))
  exact hr.comp_measurePreserving
    (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)

#print axioms actualEndBorelTarget_norm_sq
#print axioms actualEndTargetCoefficients_memLp
#print axioms actualBoundarySuspensionSource_scalarSelfDual_memLp
end KnotHolonomy.ContractRevision20261029.ActualEndTargetL2
end
