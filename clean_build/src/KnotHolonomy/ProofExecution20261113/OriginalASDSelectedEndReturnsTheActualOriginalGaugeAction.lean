import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDEndRecodingPreservesItsPhysicalWeakGaugeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCommonSmoothEndTensorHasItsSameNativeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReturnsTheActualOriginalGaugeAction

universe u

/-- Each actual original gauge has the same intertwining relation after End
selection. The unique action in those coordinates therefore gives the original
action whenever the original adjoint transitions are measurable. -/
theorem the_selected_end_gauge_action_returns_to_the_same_original_raw :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Tan := TangentSpace (𝓡 4) (M := P)
  let TanMap := Model 4 →L[ℝ] Model 4
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
    (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
    let EM := ASDWeightedGauge.EndModel
    let EV := ASDWeightedGauge.EndFiber R.bundle
    letI := R.endGeometry.fiberBundle
    letI := R.endGeometry.vectorBundle
    R.GeometryConditions ∧
    (∀ a : P,
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EV q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EV a).symmL ℝ q)) ∧
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EV a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EV q).symmL ℝ q))) ∧
    ∃ L : S.Gauge → R.Gauge,
      Continuous L ∧
      (∀ u, (L u).val.1 = u.val.1) ∧
      (∀ (u : S.Gauge) (a b : S.Configuration),
        ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
          S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1) u a b ↔
        ASDWeightedGauge.Intertwines R.bundle R.endGeometry R.atlas R.metricData.metric
          R.measure R.order R.adjoint R.reference R.nativeAdjoint R.nativeEnd (fun _ => 1) (L u) a b) ∧
      (let Ad := ASDAdjoint.AdjointModel
       let AdV := ASDAdjoint.Fiber S.bundle
       let AdMap := Ad →L[ℝ] Ad
       letI := S.adjoint.fiberBundle
       letI := S.adjoint.vectorBundle
       (∀ a : P,
         @Measurable P AdMap (borel P) (borel AdMap)
           (fun q => ((trivializationAt Ad AdV q).continuousLinearMapAt ℝ q).comp
             ((trivializationAt Ad AdV a).symmL ℝ q)) ∧
         @Measurable P AdMap (borel P) (borel AdMap)
           (fun q => ((trivializationAt Ad AdV a).continuousLinearMapAt ℝ q).comp
             ((trivializationAt Ad AdV q).symmL ℝ q))) →
       ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas S.metricData.metric
         S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd) := by
  intro K disk ν omega S G P Tan TanMap hGeom hTan
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  obtain ⟨H, D, hGeometry, hBorel, F, hF, hDist⟩ :=
    OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore.the_actual_selected_end_receives_every_original_smooth_gauge_core_with_its_positive_jet_distances
      S hTan
  let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
  let Core :=
    ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeEnd S.order
  let tensor (a : ASDConfiguration.SmoothGauge S.bundle) :=
    ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle a)
  have hPhysicalJet (c : Core) (j : Fin S.order) :
      EndHigherCovariantJets.smoothEndJetTensor R.bundle R.endGeometry R.metricData.metric
        R.reference.val.val R.nativeEnd (tensor (F c).val) (F c).property.2.1 (j.val + 1) =
      EndHigherCovariantJets.smoothEndJetTensor S.bundle S.endGeometry S.metricData.metric
        S.reference.val.val S.nativeEnd (tensor c.val) c.property.2.1 (j.val + 1) := by
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let EndTensor := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber S.bundle) 0
    let jet (T : EndTensor) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) :=
      EndHigherCovariantJets.smoothEndJetTensor S.bundle H S.metricData.metric
        S.reference.val.val D T hT (j.val + 1)
    have hCongr (U V : EndTensor)
        (hU : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel U)
        (hV : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel V)
        (h : U = V) : jet U hU = jet V hV := by
      subst V
      rfl
    have hTensor : tensor (F c).val = tensor c.val := congrArg tensor (hF c)
    have hSmooth : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (tensor c.val) :=
      hTensor ▸ (show CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (tensor (F c).val)
        from (F c).property.2.1)
    exact (hCongr _ _ (F c).property.2.1 hSmooth hTensor).trans
      (OriginalASDCommonSmoothEndTensorHasItsSameNativeJets.the_same_common_smooth_end_tensor_has_all_its_same_native_covariant_jets
        S.bundle S.endGeometry H S.metricData.metric S.reference.val.val S.nativeEnd D
        (tensor c.val) c.property.2.1 hSmooth (j.val + 1))
  obtain ⟨L, hL, hGauge, hWeak⟩ :=
    OriginalASDEndRecodingPreservesItsPhysicalWeakGaugeJets.the_same_end_core_recoding_preserves_the_literal_physical_weak_gauge_jets
      S H D F hF hDist hPhysicalJet
  have hGeomR : R.GeometryConditions := hGeometry.mpr hGeom
  have hOriginalWitness :=
    (OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse.the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse
      S hGeom).1
  have hSelectedWitness :=
    (OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse.the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse
      R hGeomR).1
  have hIntertwines (u : S.Gauge) (a b : S.Configuration) :
      ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
        S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1) u a b ↔
      ASDWeightedGauge.Intertwines R.bundle R.endGeometry R.atlas R.metricData.metric
        R.measure R.order R.adjoint R.reference R.nativeAdjoint R.nativeEnd (fun _ => 1) (L u) a b := by
    constructor
    · rintro ⟨aa, bb, T₀, ha, hb, hOld, hm, hEquation⟩
      obtain ⟨T₁, hNew⟩ := hSelectedWitness (L u).val.1 (L u).val.2 (L u).property
      refine ⟨aa, bb, T₁, ha, hb, hNew, hm, ?_⟩
      intro hOrder
      let first : Fin (S.order + 1) := ⟨1, by omega⟩
      have hFirst := hWeak u T₀ T₁ hOld hNew first
      filter_upwards [hEquation hOrder, hFirst] with q hOldEq hFirstEq
      intro v s
      change ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ first q (fun _ => v)) s +
          ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) ((L u).val.1.map q s) =
        (L u).val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) s)
      rw [← hFirstEq, hGauge u]
      exact hOldEq v s
    · rintro ⟨aa, bb, T₁, ha, hb, hNew, hm, hEquation⟩
      obtain ⟨T₀, hOld⟩ := hOriginalWitness u.val.1 u.val.2 u.property
      refine ⟨aa, bb, T₀, ha, hb, hOld, hm, ?_⟩
      intro hOrder
      let first : Fin (S.order + 1) := ⟨1, by omega⟩
      have hFirst := hWeak u T₀ T₁ hOld hNew first
      filter_upwards [hEquation hOrder, hFirst] with q hNewEq hFirstEq
      intro v s
      change ASDAdjoint.FrobeniusEnd.toEnd _ (T₀ first q (fun _ => v)) s +
          ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) (u.val.1.map q s) =
        u.val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) s)
      rw [hFirstEq, ← hGauge u]
      exact hNewEq v s
  refine ⟨H, D, hGeomR, hBorel, L, hL, hGauge, hIntertwines, ?_⟩
  intro Ad AdV AdMap hAdj
  obtain ⟨_, _, _, _, hAction⟩ :=
    OriginalASDNativeGaugeActsOnOriginalConnections.the_original_gauge_admits_its_literal_unique_action_on_original_connections
      R hGeomR hTan (fun a => (hBorel a).1) hAdj
  intro hOrder u a
  obtain ⟨b, hb, hUnique⟩ := hAction hOrder (L u) a
  exact ⟨b, (hIntertwines u a b).mpr hb, fun y hy => hUnique y ((hIntertwines u a y).mp hy)⟩

#print axioms the_selected_end_gauge_action_returns_to_the_same_original_raw

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReturnsTheActualOriginalGaugeAction
