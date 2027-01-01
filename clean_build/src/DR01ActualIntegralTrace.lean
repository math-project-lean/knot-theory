import DR01ActualTangentialFactorization
import DR01NativeIntegralOperator
import DR01TangentialIntegral

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

attribute [local instance] tangentNorm tangentNormedSpace fibreFormNorm
  fibreFormRealSpace fibreFormComplexSpace fibreFormComplete

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The actual time component preserves the original tangential kernel,
by the derived derivative square for the same local boundary inclusion. -/
theorem nativeTimeIntegrand_actual_tangential_zero
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (_hf : ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)))
      (k : ℕ) (a : SC01.PointForms (M := V) IF (k + 1)),
    (∀ p : actualOpenBoundary x d n hn V,
      (a (localBoundaryInclusion x d n hn V p)).compContinuousLinearMap
        (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0) →
    ∀ (p : actualOpenBoundary x d n hn V) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (nativeTimeIntegrand IF (openLift V f b) k a
        (localBoundaryInclusion x d n hn V p) t).compContinuousLinearMap
        (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0 := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  intro hf k a htrace p t ht
  let j := localBoundaryInclusion x d n hn V
  let P := openLift V f b
  let Q := actualLocalBoundaryHomotopy x d n hn V f b hb
  have hchain := actualLocalBoundaryHomotopy_derivative_factorization
    x d n hn V f b hb hm hface hf (t, p) ht
  have hsq : j (Q (t, p)) = P (t, j p) :=
    actualLocalBoundaryHomotopy_square x d n hn V f b hb hm hface (t, p) ht
  have htr : (a (P (t, j p))).compContinuousLinearMap (mfderiv IB IF j (Q (t, p))) = 0 := by
    have h := htrace (Q (t, p))
    change (a (j (Q (t, p)))).compContinuousLinearMap (mfderiv IB IF j (Q (t, p))) = 0 at h
    rwa [hsq] at h
  exact timeComponent_tangential_zero k (a (P (t, j p)))
    (mfderiv IB IF j p) (mfderiv IB IF j (Q (t, p)))
    (mfderivWithin (𝓘(ℝ, ℝ).prod IF) IF P (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) (t, j p))
    (mfderivWithin (𝓘(ℝ, ℝ).prod IB) IB Q
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) (t, p))
    hchain htr

/-- The actual negative Bochner integral preserves the SAME tangential
kernel. No integrability premise is added: the nonintegrable branch of the
total Bochner integral is zero, and the integrable branch uses its proven
continuous-linear-map interchange. -/
theorem nativeIntegralK_actual_tangential_zero
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (_hf : ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)))
      (k : ℕ) (a : SC01.PointForms (M := V) IF (k + 1)),
    (∀ p : actualOpenBoundary x d n hn V,
      (a (localBoundaryInclusion x d n hn V p)).compContinuousLinearMap
        (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0) →
    ∀ p : actualOpenBoundary x d n hn V,
      (nativeIntegralK IF (openLift V f b) k a
        (localBoundaryInclusion x d n hn V p)).compContinuousLinearMap
        (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0 := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  intro hf k a htrace p
  let j := localBoundaryInclusion x d n hn V
  let P := openLift V f b
  let β := nativeTimeIntegrand IF P k a (j p)
  by_cases hi : IntervalIntegrable β volume 0 1
  · exact negativeIntegral_tangential_zero k β (mfderiv IB IF j p) hi
      (fun t ht => nativeTimeIntegrand_actual_tangential_zero
        x d n hn V f b hb hm hface hf k a htrace p t ht)
  · have hz : nativeIntegralK IF P k a (j p) = 0 := by
      change -(∫ t in (0 : ℝ)..1, β t) = 0
      rw [intervalIntegral.integral_undef hi, neg_zero]
    rw [hz]
    ext v
    rfl

#print axioms nativeTimeIntegrand_actual_tangential_zero
#print axioms nativeIntegralK_actual_tangential_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
