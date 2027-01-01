import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
import KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission

/-!
The exact E21 Sobolev carrier, exposed as its proved real closed submodule.
Its physical zero tensor determines the SAME completed whole-jet array.
The equality does not assume maximal-weak density. A.e. congruence changes
only the representative of the same element and the same scalar weight.
UNVERIFIED SOURCE until exact native checking and a fresh owner audit pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
universe u

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance faithfulCompletionMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The submodule subtype reduces to the literal E21 Sobolev subtype.
Its norm is the same whole-jet Hilbert norm. -/
abbrev OriginalTensorSobolevModule (p k : ℕ) :=
  ↥(revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k)

include hS in
theorem originalUnweightedPhysical_injective (p k : ℕ)
    (u v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (hu : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a)
    (hv : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v a) : u = v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume p k
  apply Lp.ext
  filter_upwards [hu,hv] with q huq hvq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) a q = (1 : ℝ) •
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k u q at huq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) a q = (1 : ℝ) •
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k v q at hvq
  simpa only [one_smul] using huq.symm.trans hvq

theorem originalPhysical_congr (p k : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (a b : ASDAdjoint.CovariantTensor S.bundle p)
    (hu : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k phi u a)
    (hab : ∀ᵐ q ∂S.measure, a q = b q) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k phi u b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  filter_upwards [hu,hab] with q huq habq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) b q = _
  have hc :
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) b q := by
    unfold KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
    rw [habq]
  exact hc.symm.trans huq

#print axioms OriginalTensorSobolevModule
#print axioms originalUnweightedPhysical_injective
#print axioms originalPhysical_congr
end KnotHolonomy.ContractRevision20261021.FaithfulCompletion
