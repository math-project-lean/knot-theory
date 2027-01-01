import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTailPairing
import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTransposeSource

/-! The actual full-source and transpose-source encodings retain their
literal original signed product readouts. Their metric pairings with the
SAME two boundary suspensions are absolutely L1 in the ORIGINAL physical
S.measure, and the genuine compact time derivative cancels. No equality
of the two spatial boundary pairings, domain equality or spectral premise
is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualEndSmoothTestReadout ActualEndSignedL2Readback ActualSupportedEndSuspension
open ActualEndSuspensionTensor ActualEndSuspensionL2 ActualPhysicalEndIntegral ActualNormalFullSourcePairing
open ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionProductPairing
open ActualBoundarySuspensionTailPairing ActualBoundarySuspensionTransposeSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualEndSignedTestReadout_sub_smul
    (a b : CovariantTensor S.bundle 1) (c r : ℝ) (p : NativeEndProduct K side) :
    actualEndSignedTestReadout S.bundle nu circle0 c side (a - r • b) p =
      actualEndSignedTestReadout S.bundle nu circle0 c side a p -
        r • actualEndSignedTestReadout S.bundle nu circle0 c side b p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu circle0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hh (j : Fin 4) : H (oneFormLinear (a-r•b) q (e j)) =
      H (oneFormLinear a q (e j)) - r • H (oneFormLinear b q (e j)) := by
    simp only [oneFormLinear_apply,Pi.sub_apply,Pi.smul_apply,
      ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.smul_apply,map_sub,map_smul]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change c • H (oneFormLinear (a-r•b) q (e 0)) =
      c • H (oneFormLinear a q (e 0)) - r • (c • H (oneFormLinear b q (e 0)))
    rw [hh,smul_sub,smul_smul,smul_smul,mul_comm c r]
  · exact hh j.succ

include hS in
theorem actualPhysicalFullSourceEncoding_readout
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndSignedTestReadout S.bundle nu circle0 (if side then 1 else -1) side
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime) p =
        actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val) := by
  have hc : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have he : actualEndSignedTestReadout S.bundle nu circle0 (if side then 1 else -1) side
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime) p =
      actualEndSignedTestReadout S.bundle nu circle0 (if side then 1 else -1) side
        (actualEndReconstructedTensor S circle0 side anchor
          (fun r => actualScalarSignCoordinates (if side then 1 else -1)
            (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (r.1,r.2.val)))) p := by
    unfold actualEndSignedTestReadout oneFormLinear actualPhysicalFullSourceEncoding
    rw [actualEndTailZeroExtension_atPoint S side _ p ht]
  exact he.trans (actualEndSignedReconstructedTensor_readback S hS (if side then 1 else -1) hc
    circle0 side anchor (fun r => actualConeProductSource _ u w chi chiTime
      (if side then 1 else -1) (r.1,r.2.val)) p ht)

def actualPhysicalTransposeSourceEncoding
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ) :
    CovariantTensor S.bundle 1 :=
  actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime -
    (2 : ℝ) • actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime

include hS in
theorem actualPhysicalTransposeSourceEncoding_readout
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndSignedTestReadout S.bundle nu circle0 (if side then 1 else -1) side
      (actualPhysicalTransposeSourceEncoding S circle0 side anchor u w chi chiTime) p =
        actualConeProductTransposeSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val) := by
  rw [actualPhysicalTransposeSourceEncoding,actualEndSignedTestReadout_sub_smul,
    actualPhysicalFullSourceEncoding_readout S hS circle0 side anchor u w chi chiTime p ht,
    actualSignedBoundarySuspension_readback S hS (if side then 1 else -1)
      (by cases side <;> norm_num) circle0 side anchor u chiTime p ht]
  rfl

include circle0 in
private theorem tail_ae : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
    p ∈ nativeProductEndTail K side := by
  rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side circle0]
  exact ae_restrict_mem (nativeProductEndTail_measurable K side)

include hS in
/-- The exact original physical metric pairings have the SAME product
values. The two formulas are separate; equality between them still
requires the actual rough Green identity and spatial gluing. -/
theorem actualBoundarySuspension_physical_pairings
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    Integrable (actualBoundarySuspensionMetricPairing S circle0 side anchor v chi
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)) S.measure ∧
    Integrable (actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
      (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y chi chiTime)) S.measure ∧
    (∫ q, actualBoundarySuspensionMetricPairing S circle0 side anchor v chi
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime) q ∂S.measure) =
        (if side then (1 : ℝ) else -1) * (∫ t, chi t ^ 2) * inner ℝ w v ∧
    (∫ q, actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
      (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y chi chiTime) q ∂S.measure) =
        (if side then (1 : ℝ) else -1) * (∫ t, chi t ^ 2) * inner ℝ u y := by
  let f := actualBoundarySuspensionMetricPairing S circle0 side anchor v chi
    (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
  let g := actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
    (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y chi chiTime)
  have hprod := actualBoundarySuspension_productTail_pairings side hS.metric.1
    u w v y chi chiTime hchi hchiTime hc hs (if side then 1 else -1)
  have hf : (fun p => f (nativeProductEndPoint S.completion side p)) =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      (fun p : NativeEndProduct K side => inner ℝ
        (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val))
        (actualConeProductField _ v chi (p.1,p.2.val))) := by
    filter_upwards [tail_ae (K := K) (nu := nu) circle0 side] with p hp
    change actualBoundarySuspensionMetricPairing S circle0 side anchor v chi
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
      (nativeProductEndPoint S.completion side p) = _
    rw [actualBoundarySuspensionMetricPairing_atPoint S hS circle0 side anchor v chi _ p hp,
      actualPhysicalFullSourceEncoding_readout S hS circle0 side anchor u w chi chiTime p hp,
      real_inner_comm]
  have hg : (fun p => g (nativeProductEndPoint S.completion side p)) =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      (fun p : NativeEndProduct K side => inner ℝ
        (actualConeProductField _ u chi (p.1,p.2.val))
        (actualConeProductTransposeSource _ v y chi chiTime (if side then 1 else -1) (p.1,p.2.val))) := by
    filter_upwards [tail_ae (K := K) (nu := nu) circle0 side] with p hp
    change actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
      (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y chi chiTime)
      (nativeProductEndPoint S.completion side p) = _
    rw [actualBoundarySuspensionMetricPairing_atPoint S hS circle0 side anchor u chi _ p hp,
      actualPhysicalTransposeSourceEncoding_readout S hS circle0 side anchor v y chi chiTime p hp]
  have hfi : IntegrableOn f (actualPhysicalTailSet S side) S.measure :=
    (actualPhysicalTail_integrable_iff S hS circle0 side f).mpr (hprod.1.congr hf.symm)
  have hgi : IntegrableOn g (actualPhysicalTailSet S side) S.measure :=
    (actualPhysicalTail_integrable_iff S hS circle0 side g).mpr (hprod.2.1.congr hg.symm)
  have hfzero (q) (hq : q ∉ actualPhysicalTailSet S side) : f q = 0 :=
    actualBoundarySuspensionMetricPairing_zero_off_tail S circle0 side anchor v chi _ q hq
  have hgzero (q) (hq : q ∉ actualPhysicalTailSet S side) : g q = 0 :=
    actualBoundarySuspensionMetricPairing_zero_off_tail S circle0 side anchor u chi _ q hq
  refine ⟨hfi.integrable_of_forall_notMem_eq_zero hfzero,
    hgi.integrable_of_forall_notMem_eq_zero hgzero,?_,?_⟩
  · change (∫ q, f q ∂S.measure) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hfzero,
      actualPhysicalTailSet,actualPhysicalTail_integral S hS circle0 side,integral_congr_ae hf]
    exact hprod.2.2.1
  · change (∫ q, g q ∂S.measure) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgzero,
      actualPhysicalTailSet,actualPhysicalTail_integral S hS circle0 side,integral_congr_ae hg]
    exact hprod.2.2.2

#print axioms actualEndSignedTestReadout_sub_smul
#print axioms actualPhysicalFullSourceEncoding_readout
#print axioms actualPhysicalTransposeSourceEncoding_readout
#print axioms actualBoundarySuspension_physical_pairings
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalPairing
end
