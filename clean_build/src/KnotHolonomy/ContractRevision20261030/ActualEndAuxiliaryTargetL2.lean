import KnotHolonomy.ContractRevision20261030.ActualEndTargetDualCoordinates
import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear

/-!
SOURCE_ONLY. The SAME arbitrary genuine lower target has a measurable
end readout and the exact original scalar plus ordered-two norm. Its
physical self-dual representative is supplied by the original target
closure, not assumed. The original product-tail measure supplies L2.
No adjoint regularity, weak equation, Fredholmness or new Input is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualEndAuxiliaryTargetL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021
open CoreGraphSequence TensorReconstruction CovariantWeakSobolev
open ActualNativeGraphCoefficientBound ActualEndBorelOneFormCoordinates
open ActualProductEndCoordinateChart ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualCanonicalH0PhysicalReadout ActualGenuineTargetSelfDualL2
open ActualEndGenuineTargetPairing ActualEndTargetDualCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Actual representatives of both components of the same original
genuine target. Their measurable content is the exact original L2 class. -/
theorem actualAuxiliaryTarget_physical_representatives (hS : S.GeometryConditions)
    (y : actualAuxiliaryTarget S) :
    ∃ (b : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
      (∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q) ∧
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b =ᵐ[S.measure]
        (y.val.ofLp.1 : ASDGeometry.Complement S.completion → ActualEndCoefficient 0) ∧
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun q => (F q).toContinuousMultilinearMap) =ᵐ[S.measure]
        (y.val.ofLp.2 : ASDGeometry.Complement S.completion → ActualEndCoefficient 2) := by
  obtain ⟨F,hF,h2⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  let b := actualCanonicalTensor S hS 0 0 0 (actualLowerTargetScalarH0Map S y)
  refine ⟨b,F,hF,?_,h2⟩
  have h0 := actualCanonicalH0_physical S hS 0 (actualLowerTargetScalarH0Map S y)
  filter_upwards [h0] with q hq
  change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b q = _
  have he := (actualLowerTargetH0Map_zeroJets S y).1
  simpa only [nativeTensorCoefficient,
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet,one_smul,he] using hq

def actualAuxiliaryTargetEndReadout (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (y : actualAuxiliaryTarget S)
    (p : NativeEndProduct K side) : RealForm :=
  actualEndTargetDualCoordinates S z0 side anchor
    (nativeProductEndPoint S.completion side p)
    (y.val.ofLp.1 (nativeProductEndPoint S.completion side p))
    (y.val.ofLp.2 (nativeProductEndPoint S.completion side p))

/-- The measurable finite-column readout is the literal original signed
physical readout of any same-class self-dual representative, AE. -/
theorem actualAuxiliaryTargetEndReadout_physical_ae (hS : S.GeometryConditions)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (y : actualAuxiliaryTarget S) (b : CovariantTensor S.bundle 0)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q)
    (h0 : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b =ᵐ[S.measure]
      (y.val.ofLp.1 : ASDGeometry.Complement S.completion → ActualEndCoefficient 0))
    (h2 : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun q => (F q).toContinuousMultilinearMap) =ᵐ[S.measure]
      (y.val.ofLp.2 : ASDGeometry.Complement S.completion → ActualEndCoefficient 2)) :
    actualAuxiliaryTargetEndReadout S z0 side anchor y =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      actualEndGenuineTargetCoordinates S b F z0 side := by
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z0 side
  have ha0 := hP.quasiMeasurePreserving.ae (ae_restrict_of_ae h0)
  have ha2 := hP.quasiMeasurePreserving.ae (ae_restrict_of_ae h2)
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z0]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  filter_upwards [ha0,ha2,ht] with p hp0 hp2 hpt
  unfold actualAuxiliaryTargetEndReadout
  rw [← hp0,← hp2]
  exact actualEndTargetDualCoordinates_physical S hS b F z0 side anchor p hpt (hF _)

theorem actualAuxiliaryTargetEndReadout_norm_sq_ae (hS : S.GeometryConditions)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (y : actualAuxiliaryTarget S) :
    ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖actualAuxiliaryTargetEndReadout S z0 side anchor y p‖^2 =
        ‖y.val.ofLp.1 (nativeProductEndPoint S.completion side p)‖^2 +
        ‖y.val.ofLp.2 (nativeProductEndPoint S.completion side p)‖^2 := by
  obtain ⟨b,F,hF,h0,h2⟩ := actualAuxiliaryTarget_physical_representatives S hS y
  have hread := actualAuxiliaryTargetEndReadout_physical_ae S hS z0 side anchor y b F hF h0 h2
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z0 side
  have ha0 := hP.quasiMeasurePreserving.ae (ae_restrict_of_ae h0)
  have ha2 := hP.quasiMeasurePreserving.ae (ae_restrict_of_ae h2)
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z0]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  filter_upwards [hread,ha0,ha2,ht] with p hpr hp0 hp2 hpt
  rw [hpr,actualEndGenuineTargetCoordinates_norm_sq S hS b F z0 side p hpt (hF _),hp0,hp2]

/-- L2 is derived from the exact original target norm and original
physical volume. The genuine target is not replaced by arbitrary rows. -/
theorem actualAuxiliaryTargetEndReadout_memLp (hS : S.GeometryConditions) (hnu : 0 < nu)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (y : actualAuxiliaryTarget S) :
    MemLp (actualAuxiliaryTargetEndReadout S z0 side anchor y) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let P := nativeProductEndPoint S.completion side
  let eta := nativeProductEndTailMeasure K (nu : ℝ) side
  let point : NativeEndProduct K side → ActualEndBase S.completion side :=
    fun p => ⟨P p,⟨(p.1.val,p.2),rfl⟩⟩
  have hm : Measurable point :=
    (nativeProductEndPoint_contMDiff S.completion side).continuous.measurable.subtype_mk
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z0 side
  have h0 := ((Lp.memLp y.val.ofLp.1).mono_measure (Measure.restrict_le_self
    (s := nativeProductEndPoint S.completion side '' nativeProductEndTail K side))).comp_measurePreserving hP
  have h2 := ((Lp.memLp y.val.ofLp.2).mono_measure (Measure.restrict_le_self
    (s := nativeProductEndPoint S.completion side '' nativeProductEndTail K side))).comp_measurePreserving hP
  have hmeas : AEStronglyMeasurable
      (actualAuxiliaryTargetEndReadout S z0 side anchor y) eta :=
    ((actualEndTargetDualCoordinates_joint_measurable S
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu)) z0 side anchor).comp_aemeasurable
      (hm.aemeasurable.prodMk
        (h0.aestronglyMeasurable.aemeasurable.prodMk h2.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
  apply (h0.norm.add h2.norm).of_le hmeas
  filter_upwards [actualAuxiliaryTargetEndReadout_norm_sq_ae S hS z0 side anchor y] with p hp
  change ‖actualAuxiliaryTargetEndReadout S z0 side anchor y p‖ ≤
    ‖‖y.val.ofLp.1 (P p)‖ + ‖y.val.ofLp.2 (P p)‖‖
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hn0 := norm_nonneg (y.val.ofLp.1 (P p))
  have hn2 := norm_nonneg (y.val.ofLp.2 (P p))
  have hn := norm_nonneg (actualAuxiliaryTargetEndReadout S z0 side anchor y p)
  nlinarith

#print axioms actualAuxiliaryTarget_physical_representatives
#print axioms actualAuxiliaryTargetEndReadout_physical_ae
#print axioms actualAuxiliaryTargetEndReadout_norm_sq_ae
#print axioms actualAuxiliaryTargetEndReadout_memLp
end KnotHolonomy.ContractRevision20261030.ActualEndAuxiliaryTargetL2
end
