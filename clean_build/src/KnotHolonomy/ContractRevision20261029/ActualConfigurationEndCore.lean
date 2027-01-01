import KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormHessian
import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureTimeDerivative

/-! ONE original configuration core, fixed before every end and frame,
supplies SAME canonical a and SAME canonical first derivative on the
original product end.  The original order S.order-1 is retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualConfigurationEndCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit
open KnotHolonomy.ContractRevision20261021.CompletedDerivative
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualEndTensorCoreLimit ActualEndTensorCoreConvergence
open ActualWeakCurvatureTimeDerivative

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The literal original covariant derivative of the SAME configuration core. -/
def actualConfigurationCoreFirstTensor {k : ℕ}
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) : CovariantTensor S.bundle 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
    b.val.val b.val.property.1

private theorem originalCanonical_exists_same_core_pair (m : ℕ) (hm : 0 < m)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 m) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 m v
    ∃ b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 m,
      ∀ (z0 : Circle) (side : Bool),
      (∀ index : Fin 1 → Fin 4,
        MemLp (actualEndTensorComponent S (W.val 0) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (b N).val.val z0 side index -
            actualEndTensorComponent S (W.val 0) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) ∧
      (∀ index : Fin 2 → Fin 4,
        MemLp (actualEndTensorComponent S (W.val ⟨1,by omega⟩) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (actualConfigurationCoreFirstTensor S (b N)) z0 side index -
            actualEndTensorComponent S (W.val ⟨1,by omega⟩) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  obtain ⟨b,hb⟩ := sobolev_core_sequence S 1 (k+1) v
  obtain ⟨w,hw,_⟩ := originalCoreCovariantDerivative_sequence_limit_bound S hS 1 k v b hb
  have hzero := originalDerivative_sequence_zero_class S hS 1 k v w b hb hw
  have hD := originalDerivative_physical_canonicalFirst_of_zero_class S hS 1 k v w hzero
  have hA := originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 (k+1) v
  refine ⟨b,?_⟩
  intro z0 side
  constructor
  · intro index
    exact ⟨originalPhysical_endTensorComponent_memLp_two S hS 1 (k+1) v _ hA z0 side index,
      originalPhysical_end_core_tendsto S hS 1 (k+1) v _ hA b hb z0 side index⟩
  · intro index
    exact ⟨originalPhysical_endTensorComponent_memLp_two S hS 2 k w _ hD z0 side index,
      originalPhysical_end_core_tendsto S hS 2 k w _ hD
        (fun N => originalCoreCovariantDerivative S hS 1 k (b N)) hw z0 side index⟩

/-- Same original Sobolev order and one original core before all frame/end
parameters.  Both product L2 limits are literal canonical fields of the
SAME configuration, without an extra derivative realization input. -/
theorem actualConfiguration_exists_same_end_core_pair
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    ∃ b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order-1),
      ∀ (z0 : Circle) (side : Bool),
      (∀ index : Fin 1 → Fin 4,
        MemLp (actualEndTensorComponent S (canonicalBackground S hS u) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (b N).val.val z0 side index -
            actualEndTensorComponent S (canonicalBackground S hS u) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) ∧
      (∀ index : Fin 2 → Fin 4,
        MemLp (actualEndTensorComponent S (canonicalDerivative S hS u) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (actualConfigurationCoreFirstTensor S (b N)) z0 side index -
            actualEndTensorComponent S (canonicalDerivative S hS u) z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) := by
  exact originalCanonical_exists_same_core_pair S hS (S.order-1)
    (by have hm := hS.order_admissible; omega) u

/-- Genuine original product L2 for all canonical first-jet readouts. -/
theorem actualConfigurationFirst_endTensor_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (index : Fin 2 → Fin 4) :
    MemLp (actualEndTensorComponent S (canonicalDerivative S hS u) z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨b,hb⟩ := actualConfiguration_exists_same_end_core_pair S hS u
  exact ((hb z0 side).2 index).1

#print axioms actualConfiguration_exists_same_end_core_pair
#print axioms actualConfigurationFirst_endTensor_memLp_two
end KnotHolonomy.ContractRevision20261029.ActualConfigurationEndCore
end
