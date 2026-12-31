import KnotHolonomy.ProofExecution20261113.OriginalTheActualFirstEndDerivativeIsLocalOnEveryOpenPiece
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAnActualIdentityGaugeHasZeroPositiveJetOnEveryOpenIdentitySet

universe u

theorem an_actual_identity_gauge_has_zero_positive_jet_on_every_open_identity_set :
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
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let μ := S.measure;
  let H := S.endGeometry;
  let := H.fiberBundle;
  let := H.vectorBundle;
  let := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Jets := ASDWeightedGauge.WeakJets E m;
  let first := fun (hm : 0 < m) (T : Jets) (q : P) (v : Tan q) =>
    ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v));
  ∀ (w : S.Gauge) (T : Jets),
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m w.val.1 w.val.2 T →
    ∀ (hm : 0 < m) (W : Set P), IsOpen W →
      (∀ q ∈ W, ∀ s : E.Fiber q, w.val.1.map q s = s) →
      ∀ᵐ q ∂μ, q ∈ W → ∀ (v : Tan q) (s : E.Fiber q), first hm T q v s = 0 := by
  classical
  intro K disk ν omega S G P
    _charts _manifold _adjFiber _adjVector _adjSmooth
    _norm _inner _real _tower _dim _complete _adjNorm _adjInner _adjReal _meas
    E g Aref μ H
    _endFiber _endVector _endSmooth
    _F _V _Tan _TanMap _EndMap hGeom hTan hEnd m _Jets _first
    w T hT hm W hW hId
  obtain ⟨one, _, _, jet, hJet, hOne, _, _, _, hZero, _, _, _⟩ :=
    OriginalASDNativeGaugeFirstJetAndOrbit.the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence
      S hGeom hTan hEnd
  change one.val.1 = ASDWeightedGauge.ContinuousGauge.identity E at hOne
  have hReal : ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m
      one.val.1 one.val.2 (jet one) := hJet one
  have hEq (q : P) (hq : q ∈ W) : T 0 q = jet one 0 q := by
    rw [hT.1, hReal.1]
    have hMap : w.val.1.map q = one.val.1.map q := by
      rw [hOne]
      apply ContinuousLinearEquiv.ext
      funext s
      exact hId q hq s
    dsimp only [ASDWeightedGauge.gaugeTensor]
    rw [hMap]
  let i : Fin m := ⟨0, hm⟩
  have hLocal :=
    OriginalTheActualFirstEndDerivativeIsLocalOnEveryOpenPiece.the_actual_first_end_derivative_is_local_on_every_open_piece
      S hGeom W hW (T 0) (jet one 0) (T i.succ) (jet one i.succ)
      (hT.2.1 i) (hReal.2.1 i) hEq
  filter_upwards [hLocal, hZero hm] with q hq hz
  intro hqW v s
  have hEval := congrArg
    (fun A => ASDAdjoint.FrobeniusEnd.toEnd _ (A (fun _ : Fin 1 => v)) s) (hq hqW)
  exact hEval.trans (hz v s)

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
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let μ := S.measure;
  let H := S.endGeometry;
  let := H.fiberBundle;
  let := H.vectorBundle;
  let := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Jets := ASDWeightedGauge.WeakJets E m;
  let first := fun (hm : 0 < m) (T : Jets) (q : P) (v : Tan q) =>
    ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v));
  ∀ (w : S.Gauge) (T : Jets),
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m w.val.1 w.val.2 T →
    ∀ (hm : 0 < m) (W : Set P), IsOpen W →
      (∀ q ∈ W, ∀ s : E.Fiber q, w.val.1.map q s = s) →
      ∀ᵐ q ∂μ, q ∈ W → ∀ (v : Tan q) (s : E.Fiber q), first hm T q v s = 0 := an_actual_identity_gauge_has_zero_positive_jet_on_every_open_identity_set.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnActualIdentityGaugeHasZeroPositiveJetOnEveryOpenIdentitySet
