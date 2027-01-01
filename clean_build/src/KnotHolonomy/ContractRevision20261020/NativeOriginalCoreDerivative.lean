import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetShift
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetNormBounds
import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

/-! The actual first native covariant derivative is a genuine element
of the original lower-order orbifold core. The dependent rank identity
transports the ENTIRE coefficient function, so its Lp identity includes
the original moving-frame measurability, not just an equality of norms.
The full original Hilbert jet norm has an explicit finite bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreDerivative
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalOrbifoldJetPropagation
open NativeOriginalCoreJetNormBounds NativeFiniteJetNorm

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  [MeasurableSpace M] (mu : Measure M)

include hA in
/-- This is an equality of the actual Lp seminorms, which in the pinned
mathlib are infinite for nonmeasurable coefficient functions. -/
theorem nativeWeightedJet_nativeCovariantTensor_eLpNorm {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (weight : M → ℝ) (j : ℕ) (s : ℝ≥0∞) :
    eLpNorm (weightedJet F g A basis weight (nativeCovariantTensor F g A a ha) j) s mu =
      eLpNorm (weightedJet F g A basis weight a (j+1)) s mu := by
  have h := congrArg
    (fun T : NativeSmoothTensorRanks (n := n) F (V := V) =>
      eLpNorm (weightedTensor F g basis weight T.2.val) s mu)
    (nativeSmoothTensorJet_shift_rank F basis g A hA a ha j)
  simpa only [nativeSmoothTensorJet_weighted_eq] using h

end Generic

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreDerivativeMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

/-- The literal native first covariant tensor, with all original core
requirements proved on the same tensor. -/
def originalCoreCovariantDerivative (p k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  refine ⟨⟨nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val b.val.val b.val.property.1,
    nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      b.val.val b.val.property.1,?_⟩,?_⟩
  · intro j
    change eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b.val.val b.val.property.1) j.val) 2 S.measure < ⊤
    rw [nativeWeightedJet_nativeCovariantTensor_eLpNorm ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis S.metricData.metric S.nativeAdjoint.val
      S.nativeAdjoint.property.1 S.measure b.val.val b.val.property.1]
    exact b.val.property.2 ⟨j.val+1,by omega⟩
  · intro s
    exact originalOrbifoldTensor_covariant_inChart S hS s p b.val.val b.val.property.1
      (b.property s)

theorem originalCoreCovariantDerivative_value (p k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (originalCoreCovariantDerivative S hS p k b).val.val =
      nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b.val.val b.val.property.1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rfl

theorem originalCoreCovariantDerivative_component_norm (p k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+1) k
        (originalCoreCovariantDerivative S hS p k b) j‖ₑ =
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) b.val.val (j.val+1)) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have heq :
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k
          (originalCoreCovariantDerivative S hS p k b) j‖ₑ =
        eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1)
          (originalCoreCovariantDerivative S hS p k b).val.val j.val) 2 S.measure :=
    Lp.enorm_toLp ((originalCoreCovariantDerivative S hS p k b).val.property.2 j)
  apply heq.trans
  exact nativeWeightedJet_nativeCovariantTensor_eLpNorm ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis S.metricData.metric S.nativeAdjoint.val
    S.nativeAdjoint.property.1 S.measure b.val.val b.val.property.1 (fun _ => 1) j.val 2

/-- A uniform bound for the whole original Hilbert product. The finite
factor is independent of the input core tensor. -/
theorem originalCoreCovariantDerivative_jetMap_norm_bound (p k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+1) k
        (originalCoreCovariantDerivative S hS p k b)‖ₑ ≤
      (k+1 : ℝ≥0∞) * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p (k+1) b‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  calc
    _ ≤ ∑ j : Fin (k+1), ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint (p+1) k
          (originalCoreCovariantDerivative S hS p k b) j‖ₑ := nativeFiniteJet_enorm_le_sum _
    _ ≤ ∑ _j : Fin (k+1), ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p (k+1) b‖ₑ := by
      apply Finset.sum_le_sum
      intro j _
      rw [originalCoreCovariantDerivative_component_norm]
      exact originalCoreJet_L2_le_jet_norm S p (k+1) ⟨j.val+1,by omega⟩ b
    _ = _ := by simp

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreDerivative
