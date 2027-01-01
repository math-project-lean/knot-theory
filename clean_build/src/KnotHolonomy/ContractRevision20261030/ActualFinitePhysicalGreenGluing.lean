import KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
import KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent

/-!
The finite partition cancellation for the SAME physical Green current.
The two suspensions use the same original compact time cutoff, precisely
the case needed to cancel its positive square integral in the existing
physical pairing theorem.  The original completed ambient band supplies
support control, including the axis; the physical integration measure
is still S.measure.

The final local-to-global receiver below does NOT itself discharge the
actual local Green identities.  Those are to be supplied by the actual
normal and ordinary maximal-domain callers, with their original geometry.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualFinitePhysicalGreenGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualPhysicalTransposeJetMatrix
open ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionPhysicalPairing
open ActualCompactEndSupportBand ActualSignedEndSupportZero
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
open KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition

universe u v
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualBoundarySuspensionMetricPairing_zero_outside_band
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1)
    (C : Set (Completion.Ambient disk))
    (hC : ∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
      (nativeProductEndPoint S.completion side p).val ∈ C)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ C) :
    actualBoundarySuspensionMetricPairing S circle0 side anchor u chi a q = 0 := by
  by_cases ht : q ∈ actualPhysicalTailSet S side
  · obtain ⟨p, hp, rfl⟩ := ht
    have hpchi : p.2.val ∉ tsupport chi := fun hh => hq (hC p hh)
    rw [actualBoundarySuspensionMetricPairing_atPoint S hS circle0 side anchor u chi a p hp]
    change inner ℝ (chi p.2.val • u p.1) _ = 0
    rw [image_eq_zero_of_notMem_tsupport hpchi, zero_smul, inner_zero_left]
  · exact actualBoundarySuspensionMetricPairing_zero_off_tail S circle0 side anchor u chi a q ht

include hS in
theorem actualBoundaryPhysicalGreenCurrent_zero_outside_band
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (C : Set (Completion.Ambient disk))
    (hC : ∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
      (nativeProductEndPoint S.completion side p).val ∈ C)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ C) :
    actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi psi f q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hA : actualSignedBoundarySuspension S (if side then 1 else -1)
      circle0 side anchor u chi q = 0 := by
    by_cases ht : q ∈ actualPhysicalTailSet S side
    · obtain ⟨p, hp, rfl⟩ := ht
      exact actualSignedBoundarySuspension_zero_atPoint S hS (if side then 1 else -1)
        circle0 side anchor u chi p hp (fun hh => hq (hC p hh))
    · simp only [actualSignedBoundarySuspension, actualEndTailZeroExtension, if_neg ht]
  simp only [actualBoundaryPhysicalGreenCurrent, hA, ContinuousMultilinearMap.zero_apply,
    inner_zero_left, mul_zero, Finset.sum_const_zero]

include hS in
theorem actualBoundaryPhysicalGreenDifference_zero_outside_band
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (C : Set (Completion.Ambient disk))
    (hC : ∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
      (nativeProductEndPoint S.completion side p).val ∈ C)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ C) :
    actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y
      chi chiTime chi chiTime q = 0 := by
  rw [actualBoundaryPhysicalGreenDifference,
    actualBoundarySuspensionMetricPairing_zero_outside_band S hS circle0 side anchor v chi _ C hC q hq,
    actualBoundarySuspensionMetricPairing_zero_outside_band S hS circle0 side anchor u chi _ C hC q hq,
    sub_self]

/-- The finite actual physical current cancels wherever the same smooth
ambient scalars sum to one on a neighborhood. -/
theorem actualBoundaryPhysicalGreenCurrent_finset_sum_zero
    {ι : Type v} (I : Finset ι) (rho : ι → Completion.Ambient disk → ℝ)
    (hs : ∀ i ∈ I, AmbientOrbifoldSmooth S.bundle S.atlas (rho i))
    (V : Set (Completion.Ambient disk)) (hV : IsOpen V)
    (hone : ∀ p ∈ V, ∑ i ∈ I, rho i p = 1)
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ V) :
    (∑ i ∈ I, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi psi
      (fun x => rho i x.val) q) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hd := actualFiniteOrbifoldPartition_mvfderiv_sum_zero S.bundle S.atlas I rho hs V hV hone q hq
  simp only [actualBoundaryPhysicalGreenCurrent]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hde := congrArg (fun L => L
    (actualParallelEndFrame S.completion nu circle0 side anchor d q)) hd
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.zero_apply] at hde
  rw [← Finset.sum_mul, ← Finset.mul_sum, hde, mul_zero, zero_mul]

include hS in
/-- This receiver performs only the finite sum and physical integral
cancellation.  Its `hlocal` arguments must come from the genuine local
maximal Green callers; it is not a new premise of the original contract. -/
theorem actualBoundaryPhysicalGreen_finite_glue
    {ι : Type v} (I : Finset ι) (rho : ι → Completion.Ambient disk → ℝ)
    (hsmooth : ∀ i ∈ I, AmbientOrbifoldSmooth S.bundle S.atlas (rho i))
    (C V : Set (Completion.Ambient disk)) (hCV : C ⊆ V) (hV : IsOpen V)
    (hone : ∀ p ∈ V, ∑ i ∈ I, rho i p = 1)
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hC : ∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
      (nativeProductEndPoint S.completion side p).val ∈ C)
    (hlocal : ∀ i ∈ I,
      Integrable (fun q => rho i q.val * actualBoundaryPhysicalGreenDifference S circle0 side anchor
        u w v y chi chiTime chi chiTime q) S.measure ∧
      Integrable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
        (fun q => rho i q.val)) S.measure ∧
      (∫ q, rho i q.val * actualBoundaryPhysicalGreenDifference S circle0 side anchor
        u w v y chi chiTime chi chiTime q ∂S.measure) =
      -(∫ q, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
        (fun q => rho i q.val) q ∂S.measure)) :
    (∫ q, actualBoundaryPhysicalGreenDifference S circle0 side anchor
      u w v y chi chiTime chi chiTime q ∂S.measure) = 0 := by
  classical
  let D := actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y
    chi chiTime chi chiTime
  let J := fun i => actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
    (fun q => rho i q.val)
  have hsumD (q : ASDGeometry.Complement S.completion) :
      (∑ i ∈ I, rho i q.val * D q) = D q := by
    by_cases hq : q.val ∈ C
    · rw [← Finset.sum_mul, hone q.val (hCV hq), one_mul]
    · have hz : D q = 0 := actualBoundaryPhysicalGreenDifference_zero_outside_band S hS
        circle0 side anchor u w v y chi chiTime C hC q hq
      simp only [hz, mul_zero, Finset.sum_const_zero]
  have hsumJ (q : ASDGeometry.Complement S.completion) : (∑ i ∈ I, J i q) = 0 := by
    by_cases hq : q.val ∈ C
    · exact actualBoundaryPhysicalGreenCurrent_finset_sum_zero S circle0 side anchor
        I rho hsmooth V hV hone u v chi chi q (hCV hq)
    · apply Finset.sum_eq_zero
      intro i hi
      exact actualBoundaryPhysicalGreenCurrent_zero_outside_band S hS circle0 side anchor
        u v chi chi (fun q => rho i q.val) C hC q hq
  change (∫ q, D q ∂S.measure) = 0
  calc
    _ = ∫ q, ∑ i ∈ I, rho i q.val * D q ∂S.measure := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => (hsumD q).symm)
    _ = ∑ i ∈ I, ∫ q, rho i q.val * D q ∂S.measure :=
      integral_finsetSum I (fun i hi => (hlocal i hi).1)
    _ = ∑ i ∈ I, -(∫ q, J i q ∂S.measure) :=
      Finset.sum_congr rfl (fun i hi => (hlocal i hi).2.2)
    _ = -(∫ q, ∑ i ∈ I, J i q ∂S.measure) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum I (fun i hi => (hlocal i hi).2.1)]
    _ = 0 := by simp only [hsumJ, integral_zero, neg_zero]

#print axioms actualBoundaryPhysicalGreenCurrent_finset_sum_zero
#print axioms actualBoundaryPhysicalGreen_finite_glue
end KnotHolonomy.ContractRevision20261030.ActualFinitePhysicalGreenGluing
end
