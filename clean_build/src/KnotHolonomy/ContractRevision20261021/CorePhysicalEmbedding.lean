import KnotHolonomy.ContractRevision20261021.CoreGraphSequence

/-!
SOURCE ONLY. An admitted actual orbifold-smooth core element enters its own
whole-jet closure through its literal jetMap. Its physical tensor is unchanged.
This is the direct inclusion of a core, not a reverse density assertion.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.CorePhysicalEmbedding
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def coreSobolev (p k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k :=
  ⟨jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k b,
    subset_closure (mem_range_self b)⟩

theorem coreSobolev_value (p k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    (coreSobolev S p k b).val =
      jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k b := rfl

theorem coreSobolev_physical (p k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1)
      (coreSobolev S p k b) b.val.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hzero := nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint b.val.val
  filter_upwards [(b.val.property.2 0).coeFn_toLp] with q hq
  change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q =
    (1 : ℝ) • (jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k b 0 q)
  rw [one_smul]
  exact (congrFun hzero q).symm.trans hq.symm

#print axioms coreSobolev_value
#print axioms coreSobolev_physical
end KnotHolonomy.ContractRevision20261021.CorePhysicalEmbedding
