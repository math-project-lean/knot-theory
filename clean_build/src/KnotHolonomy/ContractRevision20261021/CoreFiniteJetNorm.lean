import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

/-! The actual component L2 norm is bounded by the same full finite jet norm.
This uses only the adopted E21 Lp core and finite Hilbert product. No global
Sobolev L4 or Linfty estimate is required. UNVERIFIED SOURCE until native/audit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreJetNormBoundsMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreJet_L2_le_jet_norm (p k : ℕ) (i : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val) 2 S.measure ≤
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro a
  have heq : ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k a i‖ₑ =
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val) 2 S.measure :=
    Lp.enorm_toLp (a.val.property.2 i)
  exact heq.symm.le.trans (PiLp.enorm_apply_le _ i)


#print axioms originalCoreJet_L2_le_jet_norm
end KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm
