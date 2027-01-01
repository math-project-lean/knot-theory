import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracket
import KnotHolonomy.ContractRevision20261020.PositiveWeightOriginalCoreSubmodules

/-! Exact difference algebra for the SAME original core bracket. The
core differences are genuine original core tensors, and their jet maps
are the literal differences in the fixed original Hilbert products. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracketAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalCoreBracket NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreBracketAlgebraMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

/-- Kept generic so simplification does not unfold the fixed geometric fiber
instance telescope while trying to synthesize the concrete tensor module. -/
private theorem native_add_neg_one_smul_eq_sub {V : Type*}
    [AddCommGroup V] [Module ℝ V] (a b : V) :
    a + (-1 : ℝ) • b = a - b := by
  rw [neg_one_smul, sub_eq_add_neg]

def originalBracketCoreSubtract (p k : ℕ)
    (a b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k :=
  originalOrbifoldCoreAdd S.bundle S.atlas S.adjoint S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k a
      (originalOrbifoldCoreSmul S.bundle S.atlas S.adjoint S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (-1) b)

theorem originalBracketCoreSubtract_value (p k : ℕ)
    (a b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    (originalBracketCoreSubtract S p k a b).val.val = fun q => a.val.val q-b.val.val q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  exact native_add_neg_one_smul_eq_sub (a.val.val q) (b.val.val q)

theorem originalBracketCoreSubtract_jetMap (p k : ℕ)
    (a b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (originalBracketCoreSubtract S p k a b) =
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k a -
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k b := by
  unfold originalBracketCoreSubtract
  rw [originalJetMap_add,originalJetMap_smul,neg_one_smul,sub_eq_add_neg]

theorem actualBilinearTensorProduct_sub_sub {T W : Type*}
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p r : ℕ}
    (B : W →L[ℝ] W →L[ℝ] W)
    (a a' : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W)
    (b b' : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) :
    actualBilinearTensorProduct B a b-actualBilinearTensorProduct B a' b' =
      actualBilinearTensorProduct B (a-a') b+actualBilinearTensorProduct B a' (b-b') := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.add_apply,
    actualBilinearTensorProduct_apply,map_sub,ContinuousLinearMap.sub_apply]
  abel

variable (hS : S.GeometryConditions)

theorem originalCoreTensorCommutator_jetMap_difference (p r k : ℕ) (hk : 2 ≤ k)
    (a a' : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b b' : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1)) :
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a b) -
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a' b') =
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk (originalBracketCoreSubtract S p k a a') b) +
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk a' (originalBracketCoreSubtract S r (k+1) b b')) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc :
      originalBracketCoreSubtract S (p+r) k
        (originalCoreTensorCommutator S hS p r k hk a b)
        (originalCoreTensorCommutator S hS p r k hk a' b') =
      originalOrbifoldCoreAdd S.bundle S.atlas S.adjoint S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+r) k
        (originalCoreTensorCommutator S hS p r k hk (originalBracketCoreSubtract S p k a a') b)
        (originalCoreTensorCommutator S hS p r k hk a'
          (originalBracketCoreSubtract S r (k+1) b b')) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [originalBracketCoreSubtract_value,originalOrbifoldCoreAdd_value]
    simp only [originalCoreTensorCommutator_value,originalBracketCoreSubtract_value]
    funext q
    exact actualBilinearTensorProduct_sub_sub (commutatorContinuous (S.bundle.Fiber q))
      (a.val.val q) (a'.val.val q) (b.val.val q) (b'.val.val q)
  have h := congrArg (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint (p+r) k) hc
  rw [originalBracketCoreSubtract_jetMap,originalJetMap_add] at h
  exact h

include hS in
theorem originalCoreTensorCommutator_difference_norm_bound (p r k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a a' : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (b b' : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a b) -
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a' b')‖ₑ ≤
      C * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a -
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a'‖ₑ *
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ +
      C * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a'‖ₑ *
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint r (k+1) b -
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint r (k+1) b'‖ₑ := by
  obtain ⟨C,hC,hbound⟩ := originalCoreTensorCommutator_jetMap_norm_bound S hS p r k hk
  refine ⟨C,hC,?_⟩
  intro a a' b b'
  rw [originalCoreTensorCommutator_jetMap_difference]
  have h := enorm_add_le
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk (originalBracketCoreSubtract S p k a a') b))
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk a' (originalBracketCoreSubtract S r (k+1) b b')))
  apply h.trans
  have hl := hbound (originalBracketCoreSubtract S p k a a') b
  have hr := hbound a' (originalBracketCoreSubtract S r (k+1) b b')
  rw [originalBracketCoreSubtract_jetMap] at hl hr
  exact add_le_add hl hr

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracketAlgebra
