import KnotHolonomy.ProofExecution20261113.OriginalTheChosenGaugeNeedsOnlyItsIdentityAndOnePositiveSlotAtTheTail
import KnotHolonomy.ProofExecution20261113.OriginalAnActualIdentityGaugeHasZeroPositiveJetOnEveryOpenIdentitySet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOpenIdentityPieceOfTheActualWeakGaugeKeepsTheField

universe u

theorem every_open_identity_piece_of_the_actual_weak_gauge_keeps_the_field :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let := G.ambientCharts;
  let := G.ambientManifold;
  let := S.adjoint.fiberBundle;
  let := S.adjoint.vectorBundle;
  let := S.adjoint.smoothBundle;
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let End := S.endGeometry;
  let := End.fiberBundle;
  let := End.vectorBundle;
  let := End.smoothBundle;
  let m := S.order;
  let Phys := fun (z : S.Configuration) (Z : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) z Z;
  S.GeometryConditions → Measured S →
  ∀ (w : S.Gauge) (x y : S.Configuration) (X Y : ASDAdjoint.CovariantTensor E 1),
    Phys x X → Phys y Y →
    ASDWeightedGauge.Intertwines E End S.atlas g μ m J S.reference
      Dref S.nativeEnd (fun _ => 1) w x y →
    ∀ T : ASDWeightedGauge.WeakJets E m,
      ASDWeightedGauge.WeakJetRealization E End g μ Aref S.nativeEnd m w.val.1 w.val.2 T →
      ∀ (hm : 0 < m) (W : Set P), IsOpen W →
        (∀ q ∈ W, ∀ s : E.Fiber q, w.val.1.map q s = s) →
        ∀ᵐ q ∂μ, q ∈ W →
          (∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
            ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) s = 0) ∧
          Y q = X q := by
  classical
  intro K disk ν omega S G P
    _charts _manifold _adjFiber _adjVector _adjSmooth
    _norm _inner _real _tower _dim _complete _adjNorm _adjInner _adjReal _meas
    _E _J _g _Aref _Dref _μ _End _endFiber _endVector _endSmooth
    _m _Phys hGeom hMeasured w x y X Y hx hy hw T hT hm W hW hId
  have hZero :=
    OriginalAnActualIdentityGaugeHasZeroPositiveJetOnEveryOpenIdentitySet.an_actual_identity_gauge_has_zero_positive_jet_on_every_open_identity_set
      S hGeom (fun a => (hMeasured.1 a).2.2.2) hMeasured.2 w T hT hm W hW hId
  have hField :=
    OriginalOneVanishingPositiveSlotForcesIdentityOnBothPhysicalRepresentatives.one_vanishing_positive_slot_forces_identity_on_both_physical_representatives
      S w x y X Y hx hy hw T hT hm
  filter_upwards [hZero, hField] with q hz he
  intro hq
  exact ⟨hz hq, (he (hId q hq)).2 (hz hq)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let := G.ambientCharts;
  let := G.ambientManifold;
  let := S.adjoint.fiberBundle;
  let := S.adjoint.vectorBundle;
  let := S.adjoint.smoothBundle;
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let End := S.endGeometry;
  let := End.fiberBundle;
  let := End.vectorBundle;
  let := End.smoothBundle;
  let m := S.order;
  let Phys := fun (z : S.Configuration) (Z : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) z Z;
  S.GeometryConditions → Measured S →
  ∀ (w : S.Gauge) (x y : S.Configuration) (X Y : ASDAdjoint.CovariantTensor E 1),
    Phys x X → Phys y Y →
    ASDWeightedGauge.Intertwines E End S.atlas g μ m J S.reference
      Dref S.nativeEnd (fun _ => 1) w x y →
    ∀ T : ASDWeightedGauge.WeakJets E m,
      ASDWeightedGauge.WeakJetRealization E End g μ Aref S.nativeEnd m w.val.1 w.val.2 T →
      ∀ (hm : 0 < m) (W : Set P), IsOpen W →
        (∀ q ∈ W, ∀ s : E.Fiber q, w.val.1.map q s = s) →
        ∀ᵐ q ∂μ, q ∈ W →
          (∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
            ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) s = 0) ∧
          Y q = X q := every_open_identity_piece_of_the_actual_weak_gauge_keeps_the_field.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryOpenIdentityPieceOfTheActualWeakGaugeKeepsTheField
