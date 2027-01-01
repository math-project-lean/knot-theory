import KnotHolonomy.ContractRevision20261021.DerivativeLinearMap
import KnotHolonomy.ContractRevision20261021.BracketGraphTerm

/-!
SOURCE ONLY. The principal first-derivative contribution is one bounded map
on the actual E21 completed carriers. On every original orbifold core its
output is the literal native covariant tensor, and the same whole-jet output
has the corresponding rescaled physical representative.

For a nonconstant weight this is phi * Dref(b), which is only the principal
contribution to Dref(phi * b). The additional actual d(log phi) tensor b term
is a separate construction obligation. This file does not identify the
principal contribution alone with the whole weighted operator and does not
assert Realizes, Fredholmness, an index formula, or the full03.06 conclusion.
No additional condition is attached to the original Input or Raw.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualPrincipalDerivativeTerm
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.DerivativeLinearMap
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The same completed derivative map agrees with the actual native tensor
on every original core, in the new coefficient and physical realization. -/
theorem originalDerivativeMap_physical_onCore (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p (k+1)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+1) k (fun _ => 1)
      (originalSobolevDerivativeMap S hS p k
        (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p (k+1) b))
      (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b.val.val b.val.property.1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [originalSobolevDerivativeMap_ofCore S hS p k b]
  exact originalCore_physical_self S (p+1) k
    (originalCoreCovariantDerivative S hS p k b)

include hS in
/-- One actual bounded map supplies the unscaled native derivative and its
rescaled physical contribution simultaneously. The same output is used in
both realization statements and in the global norm bound. -/
theorem originalPrincipalDerivative_nativeContribution :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ L : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
        OriginalTensorSobolevModule S 2 (S.order-1),
      (∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order,
        let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 S.order b
        let Db := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b.val.val b.val.property.1
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) (L v) Db ∧
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (S.order-1) S.weight (L v)
          (fun q => S.weight q • Db q)) ∧
      ∀ v, ‖L v‖ ≤ (S.order : ℝ) * ‖v‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hm : (S.order-1)+1 = S.order :=
    Nat.sub_add_cancel (by have := hS.order_admissible; omega)
  let P : ℕ → Prop := fun m =>
    ∃ L : OriginalTensorSobolevModule S 1 m →L[ℝ]
        OriginalTensorSobolevModule S 2 (S.order-1),
      (∀ b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m,
        let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m b
        let Db := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b.val.val b.val.property.1
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) (L v) Db ∧
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (S.order-1) S.weight (L v)
          (fun q => S.weight q • Db q)) ∧
      ∀ v, ‖L v‖ ≤ (m : ℝ) * ‖v‖
  have hp : P ((S.order-1)+1) := by
    refine ⟨originalSobolevDerivativeMap S hS 1 (S.order-1), ?_, ?_⟩
    · intro b
      dsimp only
      have hD := originalDerivativeMap_physical_onCore S hS 1 (S.order-1) b
      exact ⟨hD, originalPhysical_rescale S 2 (S.order-1) S.weight
        (originalSobolevDerivativeMap S hS 1 (S.order-1)
          (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
            S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 ((S.order-1)+1) b))
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b.val.val b.val.property.1) hD⟩
    · intro v
      simpa only [Nat.cast_add, Nat.cast_one] using
        originalSobolevDerivativeMap_norm_bound S hS 1 (S.order-1) v
  exact Eq.mp (congrArg P hm) hp

#print axioms originalDerivativeMap_physical_onCore
#print axioms originalPrincipalDerivative_nativeContribution
end KnotHolonomy.ContractRevision20261021.ActualPrincipalDerivativeTerm
