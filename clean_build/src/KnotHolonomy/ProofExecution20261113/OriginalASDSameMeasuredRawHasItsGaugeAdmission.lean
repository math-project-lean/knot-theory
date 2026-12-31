import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

noncomputable section

open MeasureTheory Manifold Bundle
  KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets

open scoped Manifold
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameMeasuredRawHasItsGaugeAdmission

universe u

set_option linter.style.haveILetI false in
/-- The four gauge admission fields of the measured original configuration on the same raw data. -/
theorem same_raw_gauge_admission :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := P);
  let ad := ASDAdjoint.AdjointModel;
  let FiberMap := ad →L[ℝ] ad;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  S.GeometryConditions →
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber S.bundle) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber S.bundle) a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber S.bundle) q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  EndFrameMeasurable S →
  ASDWeightedGauge.GaugeJetFaithfulGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order ∧
  ASDWeightedGauge.GroupAdmissionGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order ∧
  ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd ∧
  ASDWeightedGauge.OrbitEquivalenceGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd
    (fun _ => 1) := by
  intro K disk ν omega S
  dsimp only
  intro hGeom hFrame hEnd
  obtain ⟨_, one, inv, mul, _, hOne, hInv, hMul, hFaithful⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hGeom (fun a => (hFrame a).2.2.2) hEnd
  obtain ⟨_, _, _, _, hAction⟩ :=
    OriginalASDNativeGaugeActsOnOriginalConnections.the_original_gauge_admits_its_literal_unique_action_on_original_connections
      S hGeom (fun a => (hFrame a).2.2.2) hEnd (fun a => ⟨(hFrame a).1, (hFrame a).2.1⟩)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hOrbit⟩ :=
    OriginalASDNativeGaugeFirstJetAndOrbit.the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence
      S hGeom (fun a => (hFrame a).2.2.2) hEnd
  refine ⟨hFaithful, ?_, hAction, hOrbit ?_⟩
  · intro _hOrder
    exact ⟨⟨one, hOne⟩, fun x => ⟨inv x, hInv x⟩, fun x y => ⟨mul x y, hMul x y⟩⟩
  · intro a
    obtain ⟨_, hIntertwines, _⟩ := hAction hGeom.order_admissible one a
    unfold ASDWeightedGauge.Intertwines at hIntertwines
    obtain ⟨aa, _, _, haa, _⟩ := hIntertwines
    exact ⟨aa, haa⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSameMeasuredRawHasItsGaugeAdmission
