import KnotHolonomy.ContractRevision20261021.CoreReindex
import KnotHolonomy.ContractRevision20261021.CoreSubtraction

/-! The SAME original tensor slot permutation extends through the
original core closure. The actual full coefficient function, physical
representative, and whole-jet norm are retained. -/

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

namespace KnotHolonomy.ContractRevision20261021.CoreReindexAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261021.CoreReindex KnotHolonomy.ContractRevision20261021.CoreSubtraction

theorem nativeTensorReindex_sub {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    {p r : ℕ} (e : Fin p ≃ Fin r)
    (T U : Tensor (n := n) (V := V) p) :
    nativeTensorReindex e (T-U) = nativeTensorReindex e T-nativeTensorReindex e U := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreTraceAlgebraMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreTensorReindex_jetMap_difference (p r : ℕ) (e : Fin p ≃ Fin r) (k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k (originalCoreTensorReindex S e k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k (originalCoreTensorReindex S e k b') =
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k
        (originalCoreTensorReindex S e k (originalBracketCoreSubtract S p k b b')) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc : originalCoreTensorReindex S e k (originalBracketCoreSubtract S p k b b') =
      originalBracketCoreSubtract S r k
        (originalCoreTensorReindex S e k b) (originalCoreTensorReindex S e k b') := by
    apply Subtype.ext
    apply Subtype.ext
    rw [originalCoreTensorReindex_value,originalBracketCoreSubtract_value]
    simp only [originalBracketCoreSubtract_value,originalCoreTensorReindex_value]
    exact nativeTensorReindex_sub e b.val.val b'.val.val
  have h := congrArg (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint r k) hc
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h.symm

theorem originalCoreTensorReindex_difference_norm_bound (p r : ℕ) (e : Fin p ≃ Fin r) (k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k (originalCoreTensorReindex S e k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k (originalCoreTensorReindex S e k b')‖ₑ ≤
      ((k+1 : ℕ) : ℝ≥0∞) *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint p k b -
          KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint p k b'‖ₑ := by
  rw [originalCoreTensorReindex_jetMap_difference]
  have h := originalCoreTensorReindex_jetMap_norm_bound S e k
    (originalBracketCoreSubtract S p k b b')
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h

#print axioms nativeTensorReindex_sub
#print axioms originalCoreTensorReindex_jetMap_difference
#print axioms originalCoreTensorReindex_difference_norm_bound

end KnotHolonomy.ContractRevision20261021.CoreReindexAlgebra
