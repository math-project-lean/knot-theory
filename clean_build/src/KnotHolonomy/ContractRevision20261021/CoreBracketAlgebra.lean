import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261021.CoreBracket
import KnotHolonomy.ContractRevision20261021.CoreSubtraction

/-! Exact difference algebra for the SAME original core bracket. The
core differences are genuine original core tensors, and their jet maps
are the literal differences in the fixed original Hilbert products. -/

/-!
E21 UNVERIFIED DRAFT. The literal actual tensor commutator or native covariant
derivative is unchanged. Its core, jet map and all vector Lp norms are E21.
For the derivative, the SAME dependent tensor-rank identity transports the
whole new coefficient function, including measurability; this is not a
pointwise-norm transfer into an old potentially nonmeasurable vector.
The source is adopted only after exact-source and fresh-owner audit PASS.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.CoreBracketAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261021.CoreBracket KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreBracketAlgebraMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

export KnotHolonomy.ContractRevision20261021.CoreSubtraction
  (originalBracketCoreSubtract originalBracketCoreSubtract_value originalBracketCoreSubtract_jetMap)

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
    (a a' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1)) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a b) -
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a' b') =
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk (originalBracketCoreSubtract S p k a a') b) +
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk a' (originalBracketCoreSubtract S r (k+1) b b')) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc :
      originalBracketCoreSubtract S (p+r) k
        (originalCoreTensorCommutator S hS p r k hk a b)
        (originalCoreTensorCommutator S hS p r k hk a' b') =
      KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedOrbifoldCoreAdd S.bundle S.atlas S.adjoint S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+r) k
        (originalCoreTensorCommutator S hS p r k hk (originalBracketCoreSubtract S p k a a') b)
        (originalCoreTensorCommutator S hS p r k hk a'
          (originalBracketCoreSubtract S r (k+1) b b')) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [originalBracketCoreSubtract_value,KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedOrbifoldCoreAdd_value]
    simp only [originalCoreTensorCommutator_value,originalBracketCoreSubtract_value]
    funext q
    exact actualBilinearTensorProduct_sub_sub (commutatorContinuous (S.bundle.Fiber q))
      (a.val.val q) (a'.val.val q) (b.val.val q) (b'.val.val q)
  have h := congrArg (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint (p+r) k) hc
  rw [originalBracketCoreSubtract_jetMap,KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedJetMap_add] at h
  exact h

include hS in
theorem originalCoreTensorCommutator_difference_norm_bound (p r k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a a' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a b) -
        KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint (p+r) k (originalCoreTensorCommutator S hS p r k hk a' b')‖ₑ ≤
      C * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a -
        KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a'‖ₑ *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ +
      C * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a'‖ₑ *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint r (k+1) b -
        KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint r (k+1) b'‖ₑ := by
  obtain ⟨C,hC,hbound⟩ := originalCoreTensorCommutator_jetMap_norm_bound S hS p r k hk
  refine ⟨C,hC,?_⟩
  intro a a' b b'
  rw [originalCoreTensorCommutator_jetMap_difference]
  have h := enorm_add_le
    (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk (originalBracketCoreSubtract S p k a a') b))
    (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k
      (originalCoreTensorCommutator S hS p r k hk a' (originalBracketCoreSubtract S r (k+1) b b')))
  apply h.trans
  have hl := hbound (originalBracketCoreSubtract S p k a a') b
  have hr := hbound a' (originalBracketCoreSubtract S r (k+1) b b')
  rw [originalBracketCoreSubtract_jetMap] at hl hr
  exact add_le_add hl hr

#print axioms originalBracketCoreSubtract
#print axioms originalBracketCoreSubtract_value
#print axioms originalBracketCoreSubtract_jetMap
#print axioms actualBilinearTensorProduct_sub_sub
#print axioms originalCoreTensorCommutator_jetMap_difference
#print axioms originalCoreTensorCommutator_difference_norm_bound

end KnotHolonomy.ContractRevision20261021.CoreBracketAlgebra
