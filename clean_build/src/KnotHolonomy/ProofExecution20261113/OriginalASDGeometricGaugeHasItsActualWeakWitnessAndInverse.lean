import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse

universe u

open private original_weak_realization from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
open private gauge_readout_is_injective original_identity_core actual_gauge_inverse_in_same_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

/-- The original closed geometric gauge graph has its actual weak representatives,
and its physical gauge readout is faithful and contains the identity and inverses. -/
theorem the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    (∀ (u : ASDWeightedGauge.ContinuousGauge S.bundle)
      (slots : ASDWeightedGauge.PositiveJetSpace S.measure S.order),
      (u, slots) ∈ ASDWeightedGauge.GaugeJetSet S.bundle S.endGeometry S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order →
      ∃ T : ASDWeightedGauge.WeakJets S.bundle S.order,
        ASDWeightedGauge.WeakJetRealization S.bundle S.endGeometry S.metricData.metric S.measure
          S.reference.val.val S.nativeEnd S.order u slots T) ∧
    ASDWeightedGauge.GaugeJetFaithfulGoal S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order ∧
    (∃ u : S.Gauge, u.val.1 = ASDWeightedGauge.ContinuousGauge.identity S.bundle) ∧
    ∀ u : S.Gauge, ∃ v : S.Gauge,
      v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 := by
  intro K disk ν omega S hGeom
  refine ⟨?_, gauge_readout_is_injective S hGeom, original_identity_core S,
    actual_gauge_inverse_in_same_closure S⟩
  intro u slots hMem
  exact original_weak_realization S hGeom (⟨(u, slots), hMem⟩ : S.Gauge)

#print axioms the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse

end KnotHolonomy.ProofExecution20261113.OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse

