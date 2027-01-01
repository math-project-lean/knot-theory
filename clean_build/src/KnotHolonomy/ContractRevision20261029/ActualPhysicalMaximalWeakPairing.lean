import KnotHolonomy.ContractRevision20261029.ActualPhysicalEndTranspose
import KnotHolonomy.ContractRevision20261029.ActualEndSignedPhysicalPairing
import KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension

/-! The original maximal equation in the SAME physical metric measure.
The unknown is the previously constructed actual signed suspension, and the
transpose is exactly the physical-test transpose, including its minus-time
term. The whole nonzero maximal source is retained. Both physical pairings
are proved absolutely integrable. No weak derivative or H1 of the unknown
is assumed or inferred merely from this change of coordinates. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalWeakPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualEndSmoothTestReadout ActualEndSuspensionL2 ActualEndSuspensionTensor
open ActualEndSuspensionPairing ActualEndSignedL2Readback ActualEndSignedPhysicalPairing
open ActualSupportedEndSuspension ActualPhysicalEndIntegral ActualPhysicalEndTranspose

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (a : CovariantTensor S.bundle 1)
  (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel a)
  (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
  (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualPhysicalTransposePairing
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact inner ℝ
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi) q)
    (actualEndReconstructionCoefficients S z₀ side anchor
      (fun p => actualScalarSignCoordinates (if side then 1 else -1)
        (actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p)) q)

/-- The whole source is paired through the same signed four-component
coordinate isometry. Its original scalar/selfdual target reconstruction,
including the selfdual factor one half, remains `ActualSupportedEndSource`.
This definition records the coordinate pairing needed by the weak system. -/
def actualPhysicalSourcePairing
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (q : ASDGeometry.Complement S.completion) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact inner ℝ
    (actualEndReconstructionCoefficients S z₀ side anchor
      (fun p => actualScalarSignCoordinates (if side then 1 else -1)
        (actualConeProductSource (ASDGeometry.endKnot (K := K) side) u w chi chiTime
          (if side then 1 else -1) (p.1,p.2.val))) q)
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a q)

private theorem sign_mul_self : (if side then (1 : ℝ) else -1) *
    (if side then (1 : ℝ) else -1) = 1 := by
  cases side <;> norm_num

theorem actualPhysicalTransposePairing_atPoint
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (hp : 1 < p.2.val) :
    actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi
      (nativeProductEndPoint S.completion side p) =
    inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
      (actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  unfold actualPhysicalTransposePairing actualSignedBoundarySuspension
  rw [actualEndTailZeroExtension_coefficients,Set.indicator_of_mem (show
    nativeProductEndPoint S.completion side p ∈ actualPhysicalTailSet S side from ⟨p,hp,rfl⟩),
    actualEndReconstructedTensor_coefficients,
    actualEndReconstructionCoefficients_atPoint,actualEndReconstructionCoefficients_atPoint,
    actualEndBorelOneFormCoordinates_inner S hS z₀ side anchor p hp,
    actualScalarSignCoordinates_inner (if side then 1 else -1) (sign_mul_self side)]
  rfl

include hS in
theorem actualPhysicalSourcePairing_atPoint
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (hp : 1 < p.2.val) :
    actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime
      (nativeProductEndPoint S.completion side p) =
    inner ℝ (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val))
      (actualEndSignedTestReadout S.bundle nu z₀ (if side then 1 else -1) side a p) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  unfold actualPhysicalSourcePairing
  rw [← actualEndSignedReadout_coefficients S hS (if side then 1 else -1)
      (sign_mul_self side) z₀ side anchor a p hp,
    actualEndReconstructionCoefficients_atPoint,actualEndReconstructionCoefficients_atPoint,
    actualEndBorelOneFormCoordinates_inner S hS z₀ side anchor p hp,
    actualScalarSignCoordinates_inner (if side then 1 else -1) (sign_mul_self side)]

include z₀ in
private theorem tail_ae : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
    p ∈ nativeProductEndTail K side := by
  rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀]
  exact ae_restrict_mem (nativeProductEndTail_measurable K side)

variable (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
  (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
  (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)

include hchi hchiTime hcchi in
theorem actualPhysicalMaximal_pairings_integrable :
    IntegrableOn
      (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi)
      (actualPhysicalTailSet S side) S.measure ∧
    IntegrableOn (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime)
      (actualPhysicalTailSet S side) S.measure := by
  have h := actualPhysicalEndTestTranspose_pairings_integrable S hS z₀ side anchor a ha C
    hC hCend hsupp u w chi chiTime hchi hchiTime hcchi
  constructor
  · apply (actualPhysicalTail_integrable_iff S hS z₀ side _).mpr
    apply h.1.congr
    filter_upwards [tail_ae (K := K) (nu := nu) z₀ side] with p hp
    exact (actualPhysicalTransposePairing_atPoint S hS z₀ side anchor a ha C hC hCend hsupp
      u chi p hp).symm
  · apply (actualPhysicalTail_integrable_iff S hS z₀ side _).mpr
    apply h.2.congr
    filter_upwards [tail_ae (K := K) (nu := nu) z₀ side] with p hp
    exact (actualPhysicalSourcePairing_atPoint S hS z₀ side anchor a u w chi chiTime p hp).symm

include hchi hchiTime hcchi in
/-- Original maximal pair, whole source, exact actual physical tensor and
metric-volume measure; no regularity hypothesis on the rough unknown. -/
theorem actualMaximalGraph_physicalWeak_integral
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    (∫ q in actualPhysicalTailSet S side,
      actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q ∂S.measure) =
    ∫ q in actualPhysicalTailSet S side,
      actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q ∂S.measure := by
  rw [actualPhysicalTailSet,actualPhysicalTail_integral S hS z₀ side,
    actualPhysicalTail_integral S hS z₀ side]
  calc
    _ = ∫ p : NativeEndProduct K side,
        inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
          (actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p)
        ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
      apply integral_congr_ae
      filter_upwards [tail_ae (K := K) (nu := nu) z₀ side] with p hp
      exact actualPhysicalTransposePairing_atPoint S hS z₀ side anchor a ha C hC hCend hsupp u chi p hp
    _ = ∫ p : NativeEndProduct K side,
        inner ℝ (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val))
          (actualEndSignedTestReadout S.bundle nu z₀ (if side then 1 else -1) side a p)
        ∂nativeProductEndTailMeasure K (nu : ℝ) side :=
      actualMaximalGraph_physicalTranspose_integral S hS z₀ side anchor a ha C hC hCend hsupp
        u w chi chiTime hchi hchiTime hcchi huw hs
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [tail_ae (K := K) (nu := nu) z₀ side] with p hp
      exact (actualPhysicalSourcePairing_atPoint S hS z₀ side anchor a u w chi chiTime p hp).symm

#print axioms actualPhysicalTransposePairing_atPoint
#print axioms actualPhysicalSourcePairing_atPoint
#print axioms actualPhysicalMaximal_pairings_integrable
#print axioms actualMaximalGraph_physicalWeak_integral
end KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalWeakPairing
end
