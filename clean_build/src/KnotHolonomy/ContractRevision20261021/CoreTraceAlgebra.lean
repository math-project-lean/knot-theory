import KnotHolonomy.ContractRevision20261021.CoreTrace
import KnotHolonomy.ContractRevision20261021.CoreSubtraction

/-! The original core trace respects literal differences, and the
corresponding difference bound concerns the whole original jet product. -/

/-!
E21 UNVERIFIED DRAFT. Every source, output, difference and whole-jet norm
uses the new actual Borel coefficient carrier. Native covariant derivative,
metric trace, slot permutation and bracket remain the original physical
operations. A single core sequence supplies a single limit and its bound;
no conclusion is moved into Raw/Input and no reverse density is assumed.
The old generic linear/bilinear Cauchy lemmas are carrier-independent.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.CoreTraceAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast KnotHolonomy.ContractRevision20261021.CoreTrace KnotHolonomy.ContractRevision20261021.CoreSubtraction

theorem nativeTensorTraceLast_sub {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    (g : SmoothMetric (n := n) M) {p : ℕ}
    (T U : Tensor (n := n) (V := V) (p+2)) :
    nativeTensorTraceLast g (T-U) = nativeTensorTraceLast g T-nativeTensorTraceLast g U := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [nativeTensorTraceLast_apply,Pi.sub_apply,ContinuousMultilinearMap.sub_apply,
    Finset.sum_sub_distrib]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreTraceAlgebraMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreTensorTrace_jetMap_difference (p k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b') =
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k
        (originalCoreTensorTrace S hS p k (originalBracketCoreSubtract S (p+2) k b b')) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc : originalCoreTensorTrace S hS p k (originalBracketCoreSubtract S (p+2) k b b') =
      originalBracketCoreSubtract S p k
        (originalCoreTensorTrace S hS p k b) (originalCoreTensorTrace S hS p k b') := by
    apply Subtype.ext
    apply Subtype.ext
    rw [originalCoreTensorTrace_value,originalBracketCoreSubtract_value]
    simp only [originalBracketCoreSubtract_value,originalCoreTensorTrace_value]
    exact nativeTensorTraceLast_sub S.metricData.metric b.val.val b'.val.val
  have h := congrArg (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k) hc
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h.symm

theorem originalCoreTensorTrace_difference_norm_bound (p k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b')‖ₑ ≤
      (((k+1 : ℕ) : ℝ≥0∞) * 2) *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint (p+2) k b -
          KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint (p+2) k b'‖ₑ := by
  rw [originalCoreTensorTrace_jetMap_difference]
  have h := originalCoreTensorTrace_jetMap_norm_bound S hS p k
    (originalBracketCoreSubtract S (p+2) k b b')
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h

#print axioms nativeTensorTraceLast_sub
#print axioms originalCoreTensorTrace_jetMap_difference
#print axioms originalCoreTensorTrace_difference_norm_bound

end KnotHolonomy.ContractRevision20261021.CoreTraceAlgebra
