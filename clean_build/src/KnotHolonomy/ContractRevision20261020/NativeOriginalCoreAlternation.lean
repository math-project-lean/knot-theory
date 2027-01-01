import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreReindex
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracketAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeOperatorCoefficientBound

/-! Full antisymmetrization of the same original two-tensor remains in
the exact original orbifold core. Its alternating representative agrees
pointwise with the original tensor; every jet keeps its original admission. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreAlternation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus NativeOriginalCoreReindex NativeOriginalCoreBracketAlgebra
open NativeWeakCurvatureConstruction


universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreAlternationMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

def originalCoreFullAlternation (k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k) :
    ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k :=
  originalBracketCoreSubtract S 2 k b
    (originalCoreTensorReindex S (Equiv.swap (0 : Fin 2) 1) k b)

theorem originalCoreFullAlternation_value (k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k) :
    (originalCoreFullAlternation S k b).val.val =
      fun q => (nativeTensorExteriorOutput S.bundle b.val.val q).toContinuousMultilinearMap := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [originalCoreFullAlternation,originalBracketCoreSubtract_value,
    originalCoreTensorReindex_value]
  rfl

def originalCoreExteriorForm (k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k) : ASDClosedGraph.TwoForm S.bundle :=
  nativeTensorExteriorOutput S.bundle b.val.val

theorem originalCoreExteriorForm_agrees (k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k) (q : ASDGeometry.Complement S.completion) :
    (originalCoreFullAlternation S k b).val.val q =
      (originalCoreExteriorForm S k b q).toContinuousMultilinearMap := by
  rw [originalCoreFullAlternation_value]
  rfl

theorem originalCoreFullAlternation_jetMap_norm_bound (k : ℕ)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k) :
    ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k (originalCoreFullAlternation S k b)‖ₑ ≤
      (1+((k+1 : ℕ) : ℝ≥0∞)) *
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k b‖ₑ := by
  rw [originalCoreFullAlternation,originalBracketCoreSubtract_jetMap]
  refine (enorm_sub_le).trans ?_
  have h := originalCoreTensorReindex_jetMap_norm_bound S (Equiv.swap (0 : Fin 2) 1) k b
  calc
    _ ≤ ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k b‖ₑ +
        ((k+1 : ℕ) : ℝ≥0∞) *
          ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 k b‖ₑ := add_le_add le_rfl h
    _ = _ := by rw [add_mul,one_mul]

#print axioms originalCoreFullAlternation
#print axioms originalCoreFullAlternation_jetMap_norm_bound

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreAlternation
