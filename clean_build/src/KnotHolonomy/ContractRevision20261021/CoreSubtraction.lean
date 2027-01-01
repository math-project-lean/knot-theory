import KnotHolonomy.ContractRevision20261021.CoreSubmodules

/-!
Literal subtraction in the SAME revised actual orbifold core and its complete
finite jet array. This algebra needs no nonlinear Sobolev multiplication bound.
The public helper names are retained for compatibility with the draft bracket
proof. No adopted module or historical original is changed by this factorization.
UNVERIFIED SOURCE until exact-source and fresh owner audit both pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.CoreSubtraction
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance coreSubtractionMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

/-- Kept generic so simplification does not unfold the fixed geometric fiber
instance telescope while trying to synthesize the concrete tensor module. -/
private theorem native_add_neg_one_smul_eq_sub {V : Type*}
    [AddCommGroup V] [Module ℝ V] (a b : V) :
    a + (-1 : ℝ) • b = a - b := by
  rw [neg_one_smul, sub_eq_add_neg]

def originalBracketCoreSubtract (p k : ℕ)
    (a b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k :=
  KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedOrbifoldCoreAdd S.bundle S.atlas S.adjoint S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k a
      (KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedOrbifoldCoreSmul S.bundle S.atlas S.adjoint S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (-1) b)

theorem originalBracketCoreSubtract_value (p k : ℕ)
    (a b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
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
    (a b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (originalBracketCoreSubtract S p k a b) =
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k a -
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k b := by
  unfold originalBracketCoreSubtract
  rw [KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedJetMap_add,KnotHolonomy.ContractRevision20261021.CoreSubmodules.revisedJetMap_smul,neg_one_smul,sub_eq_add_neg]

#print axioms originalBracketCoreSubtract
#print axioms originalBracketCoreSubtract_value
#print axioms originalBracketCoreSubtract_jetMap
end KnotHolonomy.ContractRevision20261021.CoreSubtraction
