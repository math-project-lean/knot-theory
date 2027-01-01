import KnotHolonomy.ContractRevision20261021.CoreDerivative
import KnotHolonomy.ContractRevision20261021.CoreSubtraction

/-! Literal differences for the original native derivative core map.
The estimate controls the entire prescribed output jet array by the
entire prescribed input jet array, ready for original-core completion. -/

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
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CoreDerivativeAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261021.CoreDerivative KnotHolonomy.ContractRevision20261021.CoreSubtraction

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem nativeJetAt_sub (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b)
    (j : ℕ) (q : M) (v : Fin (tensorRank p j) → TangentSpace (𝓡 n) q) :
    jetAt F g A (fun x => a x-b x) j q v =
      jetAt F g A a j q v-jetAt F g A b j q v := by
  have heq : (fun x => a x-b x) = (fun x => a x+(-1 : ℝ) • b x) := by
    funext x
    rw [neg_one_smul,sub_eq_add_neg]
  have hneg := smoothTensor_smul F b hb (fun _ => (-1 : ℝ)) contMDiff_const
  rw [heq,jetAt_add_of_smoothTensor F g A hA a _ ha hneg,
    jetAt_const_smul_of_smoothTensor F g A hA b hb]
  rw [neg_one_smul,sub_eq_add_neg]

end Generic

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreDerivativeAlgebraMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreCovariantDerivative_jetMap_difference (p k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k (originalCoreCovariantDerivative S hS p k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k (originalCoreCovariantDerivative S hS p k b') =
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k
        (originalCoreCovariantDerivative S hS p k (originalBracketCoreSubtract S p (k+1) b b')) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc : originalCoreCovariantDerivative S hS p k (originalBracketCoreSubtract S p (k+1) b b') =
      originalBracketCoreSubtract S (p+1) k
        (originalCoreCovariantDerivative S hS p k b) (originalCoreCovariantDerivative S hS p k b') := by
    apply Subtype.ext
    apply Subtype.ext
    rw [originalBracketCoreSubtract_value]
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        (originalBracketCoreSubtract S p (k+1) b b').val.val 1 q v =
      jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b.val.val 1 q v -
        jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b'.val.val 1 q v
    rw [originalBracketCoreSubtract_value]
    exact nativeJetAt_sub ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      S.nativeAdjoint.property.1 b.val.val b'.val.val b.val.property.1 b'.val.property.1 1 q v
  have h := congrArg (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint (p+1) k) hc
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h.symm

theorem originalCoreCovariantDerivative_difference_norm_bound (p k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k (originalCoreCovariantDerivative S hS p k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k (originalCoreCovariantDerivative S hS p k b')‖ₑ ≤
      (k+1 : ℝ≥0∞) *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint p (k+1) b -
          KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint p (k+1) b'‖ₑ := by
  rw [originalCoreCovariantDerivative_jetMap_difference]
  have h := originalCoreCovariantDerivative_jetMap_norm_bound S hS p k
    (originalBracketCoreSubtract S p (k+1) b b')
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h

#print axioms originalCoreCovariantDerivative_difference_norm_bound

end KnotHolonomy.ContractRevision20261021.CoreDerivativeAlgebra
