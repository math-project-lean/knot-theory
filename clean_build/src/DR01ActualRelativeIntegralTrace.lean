import DR01ActualIntegralTrace
import SC01ActualLocalForms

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

/-- SC01's original local trace vanishes exactly when its literal pointwise
tangential pullback vanishes. The relative condition is not replaced. -/
theorem localTrace_zero_iff_pointwise (V : TopologicalSpace.Opens F) (k : ℕ)
    (a : localForms x d n hn V k) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    localTrace x d n hn V k a = 0 ↔
      ∀ p : actualOpenBoundary x d n hn V,
        (a.val (localBoundaryInclusion x d n hn V p)).compContinuousLinearMap
          (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0 := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  constructor
  · intro h p
    exact congrArg (fun w : localBoundaryForms x d n hn V k => w.val p) h
  · intro h
    apply Subtype.ext
    funext p
    exact h p

/-- Every actual relative form supplies precisely the same raw tangential
kernel required by the integral-preservation theorem. -/
theorem localRelative_pointwise_trace_zero (V : TopologicalSpace.Opens F) (k : ℕ)
    (a : localRelative x d n hn V k) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ p : actualOpenBoundary x d n hn V,
      (a.val.val (localBoundaryInclusion x d n hn V p)).compContinuousLinearMap
        (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0 := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  exact (localTrace_zero_iff_pointwise x d n hn V k a.val).mp a.property

/-- On the same actual face, the actual negative homotopy integral of an
SC01-relative form has zero tangential restriction. Smoothness of the output
is established separately; no replacement relative complex is introduced. -/
theorem nativeIntegralK_of_localRelative_trace_zero
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (_hf : ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)))
      (k : ℕ) (a : localRelative x d n hn V (k + 1))
      (p : actualOpenBoundary x d n hn V),
      (nativeIntegralK IF (openLift V f b) k a.val.val
        (localBoundaryInclusion x d n hn V p)).compContinuousLinearMap
        (mfderiv IB IF (localBoundaryInclusion x d n hn V) p) = 0 := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  intro hf k a p
  exact nativeIntegralK_actual_tangential_zero x d n hn V f b hb hm hface hf k
    a.val.val (localRelative_pointwise_trace_zero x d n hn V (k + 1) a) p

#print axioms localTrace_zero_iff_pointwise
#print axioms localRelative_pointwise_trace_zero
#print axioms nativeIntegralK_of_localRelative_trace_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
