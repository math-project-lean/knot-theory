import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftJoinsTheSameNativeLowPairAndPuncturedConeTests
import KnotHolonomy.ProofExecution20261113.OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceSuppliesTheTranslatedStripForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedNativeForcingHasItsSameOrdinaryAnchorWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedConnectionHasItsFourPhysicalOrdinaryAnchorJetArrays
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder

open private cover_gram_is_metric_gram trace_through_cover from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

universe u

private def the_actual_ordinary_transported_hessian_difference_is_the_same_closed_operator_on_its_weak_jetsExpected : Prop :=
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∀ (e : Bool) (a₀ : P) (Uend : Set P), IsOpen Uend → a₀ ∈ Uend → Uend ⊆ region e →
          let V := Model 4;
          let c := extChartAt (𝓡 4) a₀;
          let U := AdjointTensorChartReadout.chartDomain E J a₀;
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let vol := (volume : Measure V);
          let r := Module.finrank ℝ ad;
          let Tensor := ASDAdjoint.CovariantTensor E 1;
          let F := EuclideanSpace ℝ (Fin r);
          let I := TensorHSReadout.Index 4 r 1;
          let Coeff := EuclideanSpace ℝ I;
          let b := stdOrthonormalBasis ℝ ad;
          let slot := fun i : Fin 4 => fun _ : Fin 1 => i;
          let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
          let val := fun (T : Tensor) (q : P) =>
            (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
              ad g q ASDDomains.coefficientBasis (T q) : Z);
          let W := fun (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
              (O : Set V) (k : ℕ) (jets : List (Fin 4) → Lp H 2 (vol.restrict O)) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
              ∀ v : V → H, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂(vol.restrict O)) =
                  -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂(vol.restrict O));
          let iter := fun (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
              (word : List (Fin 4)) (v : V → H) =>
            word.foldr (fun i h z => fderiv ℝ h z (d i)) v;
          ∀ (L : V ≃L[ℝ] V) (Uhat O : Set V),
            let coord := fun x : V => c a₀ + L x;
            let qMap := fun x : V => c.symm (coord x);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
            let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
            let ΩO := c.source ∩ c ⁻¹' (coord '' O);
            let flat := vol.restrict O;
            let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
            IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
            Uhat ⊆ coord ⁻¹' U → IsOpen Ω → Ω ⊆ Uend →
            ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
            Measure.map qMap phys = μ.restrict ΩO →
            ContDiffOn ℝ ∞ (fun z => readTime e (qMap z)) Uhat →
            let w := fun z => S.weight (qMap z);
            let s := S.order;
            let T0 := ASDAdjoint.CovariantTensor E 0;
            let E0 := F →L[ℝ] F;
            let Z0 := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let val0 := fun (T : T0) (q : P) =>
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
                ad g q ASDDomains.coefficientBasis (T q) : Z0);
            let fiber := fun z : V =>
              (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap z);
            let read0 := fun (T : T0) (z : V) => b.repr (fiber z (T (qMap z) 0));
            let dir := fun (z : V) (i : Fin 4) =>
              mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap z (d i);
            let Mat := Matrix (Fin 4) (Fin 4) ℝ;
            let gram := fun z : V => (fun i j : Fin 4 => g.tensor (qMap z) (dir z i) (dir z j) : Mat);
            let ginv := fun (i j : Fin 4) (z : V) => (@Inv.inv Mat Matrix.inv (gram z)) i j;
            let grad := fun (v : V → F) (i : Fin 4) (z : V) => fderiv ℝ v z (d i);
            ∀ (Osmall : Set V), IsOpen Osmall → IsCompact (closure Osmall) → closure Osmall ⊆ O →
            (∃ (R rInner : ℝ), 0 < rInner ∧ rInner < R ∧
              O = Metric.ball (0 : V) R ∧ Osmall = Metric.ball (0 : V) rInner ∧
              Metric.closedBall (0 : V) R ⊆
                Uhat ∩ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi}) →
            ∀ (gV : SmoothMetric (n := 4) V)
              (B : Fin 4 → V → E0) (H : V → F →L[ℝ] F →L[ℝ] F),
              (∀ z ∈ Uhat, Matrix.PosDef (gram z)) →
              (∀ z ∈ Uhat, ∀ i j : Fin 4,
                gV.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d i))
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d j)) = gram z i j) →
              (∀ i, ContDiffOn ℝ ∞ (B i) Uhat) → ContDiffOn ℝ ∞ H Uhat →
              (∀ z ∈ Uhat, ∀ a b₀ : ASDAdjoint.Fiber E (qMap z),
                H z (b.repr (fiber z a)) (b.repr (fiber z b₀)) =
                  b.repr (fiber z (originalAdjointCommutator (E.Fiber (qMap z)) a b₀))) →
              (∀ T : T0, CovariantSobolev.SmoothTensor ad T → ∀ z ∈ Uhat, ∀ i : Fin 4,
                b.repr (fiber z (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap z)
                  (fun _ => dir z i))) = grad (read0 T) i z + B i z (read0 T z)) →
              let Γ := fun (i j p : Fin 4) (z : V) =>
                (originalCoverChristoffelLinear gV z (d i) (d j)).ofLp p;
              let Bφ := fun (i : Fin 4) (z : V) =>
                B i z + ((w z)⁻¹ * fderiv ℝ w z (d i)) • ContinuousLinearMap.id ℝ F;
              let mass := fun (M : Set V) (n : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict M)) =>
                ∑ k : Fin (n+1), ∑ w : Fin k.val → Fin 4, ‖jets (List.ofFn w)‖;
              let small := vol.restrict Osmall;
              let C2 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 2;
              let jet2 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 2;
              let Jet0 := ASDDomains.JetSpace μ 0 0;
              let Jet2 := ASDDomains.JetSpace μ 0 2;
              let Native := fun (p k : ℕ) => ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
              4 ≤ s →
              ∀ (m : ℕ), m+1 ≤ s →
              ∃ D > (0 : ℝ),
              ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
                  let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
                  f.source = region e → f.target = tail →
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
                  (∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
                    g.tensor q v v' = g.tensor (f q)
                      (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) →
                  (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                    (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                    f (ASDGeometry.endPoint G e z hz) =
                      ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                        (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
                  let push : P → P := by classical exact (region e).piecewise f id;
                  let target := {q : P | q ∈ tail ∧ f.symm q ∈ ΩO};
                  MeasurePreserving push (μ.restrict ΩO) (μ.restrict target) →
                  let pulledSlot := fun (A : Tensor) (i : Fin 4) (z : V) =>
                    b.repr (fiber z (originalActualAdjointTensorPullback E J e f A (qMap z)
                      (fun _ : Fin 1 => dir z i)));
                  let JetA := ASDDomains.JetSpace μ 1 s;
                  ∀ (XA : Submodule ℝ JetA), (XA : Set JetA) = Native 1 s →
                  ∀ (A : Tensor) (aH : XA)
                    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
                    CovariantSobolev.SmoothTensor ad A →
                    (∀ᵐ q ∂μ, val A q = S.weight q • aH.val.ofLp 0 q) →
                  ∀ (X : Submodule ℝ Jet2) (Y : Submodule ℝ Jet0),
                    (X : Set Jet2) = Native 0 2 → (Y : Set Jet0) = Native 0 0 →
                    ∀ (L₀ Nref : X →L[ℝ] Y) (G₀ : Lp Z0 2 μ →L[ℝ] Lp F 2 flat)
                      (dx : Fin 4 → X →L[ℝ] Lp F 2 flat),
                      (∀ T : T0, ∀ h : Lp Z0 2 μ, (fun q => h q) =ᵐ[μ] val0 T →
                        (fun z : V => G₀ h z) =ᵐ[flat]
                          read0 (originalActualAdjointTensorPullback E J e f T)) →
                      (∀ (u : C2) (x : X), x.val = jet2 u →
                        let U := fun q => S.weight q • u.val.val q;
                        let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA U;
                        let ref := scalarNativeDeltaCore E J g S.reference.val.val Dref U;
                        (fun q => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
                          val0 (fun q => (S.weight q)⁻¹ • (actual q - ref q))) →
                      (∀ (x : X) i (v : V → F), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                        (∫ z : V, inner ℝ (dx i x z) (v z) ∂flat) =
                          -(∫ z : V, inner ℝ (G₀ (x.val.ofLp 0) z) (grad v i z) ∂flat)) →
                      ∃ ajet : Fin 4 → List (Fin 4) → Lp F 2 flat,
                        (∀ i, W F O s (ajet i)) ∧
                        (∀ i, (fun z : V => ajet i [] z) =ᵐ[phys] pulledSlot A i) ∧
                        (∀ i word, word.length ≤ s → ‖ajet i word‖ ^ 2 ≤
                          D * ∑ j : Fin (s+1), (∫ q in target, ‖aH.val.ofLp j q‖ ^ 2 ∂μ)) ∧
                        ∀ (x : X) (u : List (Fin 4) → Lp F 2 flat),
                          W F O (m+1) u →
                          (fun z : V => u [] z) =ᵐ[flat] (fun z => G₀ (x.val.ofLp 0) z) →
                          let c0 := fun (j : Fin 4) (z : V) => H z (ajet j [] z) (u [] z);
                          let c1 := fun (i j : Fin 4) (z : V) =>
                            (fderiv ℝ H z (d i)) (ajet j [] z) (u [] z) +
                              H z (ajet j [i] z) (u [] z) + H z (ajet j [] z) (u [i] z);
                          let diff := fun z : V =>
                            -(∑ i : Fin 4, ∑ j : Fin 4, ginv i j z •
                              (c1 i j z + Bφ i z (c0 j z) +
                                H z (ajet i [] z) (u [j] z + Bφ j z (u [] z)) +
                                H z (ajet i [] z) (c0 j z) -
                                ∑ p : Fin 4, Γ i j p z • c0 p z));
                          ∃ out : List (Fin 4) → Lp F 2 small,
                            W F Osmall m out ∧
                            ((fun z : V => out [] z) =ᵐ[small] diff) ∧
                            ((fun z : V => out [] z) =ᵐ[small]
                              fun z => G₀ (((L₀-Nref) x).val.ofLp 0) z) ∧
                            ∀ word, word.length ≤ m →
                              let MA := ∑ i : Fin 4, mass O s (ajet i);
                              ‖out word‖ ≤ D * (MA+MA^2) * mass O (m+1) u


private def recordBoundary (stage : String) : IO Unit := do
  let now ← IO.monoMsNow
  IO.FS.withFile "B1529_ACTUAL_ORDINARY_BOUNDARIES.log" .append fun out => do
    out.putStrLn s!"B1529:{stage}:NOT_PASS {now}"
    out.flush

run_cmd recordBoundary "SOURCE_BEGIN"

set_option linter.style.haveILetI false in
private theorem actualFixedFrameComm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a q : ASDGeometry.Complement G),
      q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      ∀ t v : ASDAdjoint.Fiber E q,
        let r := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
        r (originalAdjointCommutator (E.Fiber q) t v) =
          originalModelCommutatorBilinear (r t) (r v) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a q hq t v r
  let e := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt ℝ q hq
  have he : (e : ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.AdjointModel) = r :=
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).coe_continuousLinearEquivAt_eq' hq
  rw [← he]
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (e _) =
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutatorBilinear (e t) (e v))
  rw [J.frame_conjugation, originalModelCommutatorBilinear_full_value,
    J.frame_conjugation, J.frame_conjugation]
  apply ContinuousLinearMap.ext
  intro x
  let U := J.unitaryFrame a q hq
  change U (ASDAdjoint.AdjointFiber.toEnd _ t (ASDAdjoint.AdjointFiber.toEnd _ v (U.symm x)) -
      ASDAdjoint.AdjointFiber.toEnd _ v (ASDAdjoint.AdjointFiber.toEnd _ t (U.symm x))) =
    U (ASDAdjoint.AdjointFiber.toEnd _ t (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ v (U.symm x))))) -
      U (ASDAdjoint.AdjointFiber.toEnd _ v (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ t (U.symm x)))))
  simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]

/-- Equality of a variable coefficient with its fixed genuine-frame value on an
open set fixes its derivative there as well. -/
private theorem fixedFrameDerivative
    {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (O : Set M) (hO : IsOpen O)
    (H : M → A) (H₀ : A) (hH : ∀ z ∈ O, H z = H₀)
    (z : M) (hz : z ∈ O) : fderiv ℝ H z = 0 := by
  have hGerm : H =ᶠ[𝓝 z] fun _ => H₀ :=
    (show ∀ᶠ t in 𝓝 z, t ∈ O from hO.mem_nhds hz).mono hH
  rw [hGerm.fderiv_eq]
  exact fderiv_const_apply H₀

/-- A weak first slot is uniquely determined by the same zeroth slot.
The auxiliary array only needs order one. -/
private theorem firstSlotOfSameWeakValue
    {r : ℕ} (O : Set (Model 4)) (hO : IsOpen O)
    (z : List (Fin 4) → Lp (EuclideanSpace ℝ (Fin r)) 2 ((volume : Measure (Model 4)).restrict O))
    (u₀ : Lp (EuclideanSpace ℝ (Fin r)) 2 ((volume : Measure (Model 4)).restrict O))
    (D : Fin 4 → Lp (EuclideanSpace ℝ (Fin r)) 2 ((volume : Measure (Model 4)).restrict O))
    (hz : ∀ (word : List (Fin 4)) (i : Fin 4), word.length < 1 →
      ∀ v : Model 4 → EuclideanSpace ℝ (Fin r), ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O →
      (∫ x, inner ℝ (z (i :: word) x) (v x) ∂((volume : Measure (Model 4)).restrict O)) =
        -(∫ x, inner ℝ (z word x) (fderiv ℝ v x (EuclideanSpace.single i 1)) ∂((volume : Measure (Model 4)).restrict O)))
    (hD : ∀ (i : Fin 4) (v : Model 4 → EuclideanSpace ℝ (Fin r)),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
        (∫ x, inner ℝ (D i x) (v x) ∂((volume : Measure (Model 4)).restrict O)) =
          -(∫ x, inner ℝ (u₀ x) (fderiv ℝ v x (EuclideanSpace.single i 1)) ∂((volume : Measure (Model 4)).restrict O)))
    (h0 : z [] = u₀) :
    ∀ i, z [i] = D i := by
  let B := EuclideanSpace ℝ (Fin r)
  let μ := (volume : Measure (Model 4)).restrict O
  let a : List (Fin 4) → Lp B 2 μ := fun w =>
    match w with
    | [] => u₀
    | [i] => D i
    | _ :: _ :: _ => 0
  have hA (word : List (Fin 4)) (i : Fin 4) (hw : word.length < 1)
      (v : Model 4 → B) (hv : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) :
      (∫ x, inner ℝ (a (i :: word) x) (v x) ∂μ) =
        -(∫ x, inner ℝ (a word x) (fderiv ℝ v x (EuclideanSpace.single i 1)) ∂μ) := by
    have hnil : word = [] := List.length_eq_zero_iff.mp (by omega)
    subst word
    exact hD i v hv.1 hv.2.1 hv.2.2
  obtain ⟨R, _, hR, _, hunique⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r O O hO hO (Subset.rfl)
  have hid (f : Lp B 2 μ) : R f = f := Lp.ext (hR f)
  intro i
  have hz0 : R (z []) = a [] := (hid (z [])).trans h0
  exact (hid (z [i])).symm.trans (hunique 1 1 z a hz hA hz0 [i] (by simp) (by simp))

run_cmd recordBoundary "FIXED_FRAME_AND_SAME_FIRST_WEAK_SLOT"


section ClosedOrdinaryRead

private abbrev V4 := Model 4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem smoothDeterminant {U : Set V4} {g : V4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (g x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem smoothInverseEntry {U : Set V4} {g : V4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hPos : ∀ x ∈ U, Matrix.PosDef (g x)) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (@Inv.inv Mat4 Matrix.inv (g x)) i j) U := by
  have hDet : ∀ x ∈ U, Matrix.det (g x) ≠ 0 := fun x hx =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hPos x hx).isUnit)
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (g x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply smoothDeterminant
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((smoothDeterminant h).inv hDet).mul hAdj

private theorem boundedFieldLpMap
    {M F : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure M) (L : M → F →L[ℝ] F)
    (hL : AEStronglyMeasurable L μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖L x‖ ≤ C) :
    ∃ M₀ : Lp F 2 μ →L[ℝ] Lp F 2 μ, ‖M₀‖ ≤ C ∧
      ∀ a, (fun x => M₀ a x) =ᵐ[μ] fun x => L x (a x) := by
  have hMeas (a : Lp F 2 μ) : AEStronglyMeasurable (fun x => L x (a x)) μ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.comp_aestronglyMeasurable
      (hL.prodMk (Lp.aestronglyMeasurable a))
  have hMul (a : Lp F 2 μ) :
      ∀ᵐ x ∂μ, ‖L x (a x)‖ ≤ C * ‖a x‖ :=
    hbound.mono fun x hx =>
      ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hLp (a : Lp F 2 μ) : MemLp (fun x => L x (a x)) 2 μ :=
    (Lp.memLp a).of_le_mul (hMeas a) (hMul a)
  let Mp (a : Lp F 2 μ) := (hLp a).toLp (fun x => L x (a x))
  have hMp (a : Lp F 2 μ) : (fun x => Mp a x) =ᵐ[μ] fun x => L x (a x) :=
    (hLp a).coeFn_toLp
  let M₁ : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := Mp
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [hMp (a+b), hMp a, hMp b, Lp.coeFn_add a b,
          Lp.coeFn_add (Mp a) (Mp b)] with x hab ha hb hsum hout
        change Mp (a+b) x = (Mp a + Mp b) x
        simp only [Pi.add_apply] at hsum hout
        rw [hab, hout, hsum, map_add, ha, hb]
      map_smul' := by
        intro c a
        apply Lp.ext
        filter_upwards [hMp (c • a), hMp a, Lp.coeFn_smul c a,
          Lp.coeFn_smul c (Mp a)] with x hca ha hsmul hout
        change Mp (c • a) x = (c • Mp a) x
        simp only [Pi.smul_apply] at hsmul hout
        rw [hca, hout, hsmul, map_smul, ha] }
  have hNorm (a : Lp F 2 μ) : ‖M₁ a‖ ≤ C * ‖a‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hMp a, hMul a] with x ha hx
    change ‖Mp a x‖ ≤ _
    rw [ha]
    exact hx
  exact ⟨M₁.mkContinuous C hNorm, M₁.mkContinuous_norm_le hC hNorm, hMp⟩

/-- The coefficient of a continuous pointwise operator field can be taken on
the compact closure of the ordinary patch. The same values are used in its
bounded closed extension. -/
private theorem localSmoothFieldLpMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U O : Set V4} (hO : IsOpen O) (hCompact : IsCompact (closure O))
    (hOU : closure O ⊆ U)
    (L : V4 → F →L[ℝ] F) (hL : ContDiffOn ℝ ∞ L U) :
    let μ := (volume : Measure V4).restrict O;
    ∃ M₀ : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ a, (fun x => M₀ a x) =ᵐ[μ] fun x => L x (a x) := by
  intro μ
  have hLS : ContinuousOn L (closure O) := hL.continuousOn.mono hOU
  have hLO : ContinuousOn L O := hLS.mono subset_closure
  have hm : AEStronglyMeasurable L μ := hLO.aestronglyMeasurable hO.measurableSet
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hLS
  obtain ⟨M₀, _, hM⟩ := boundedFieldLpMap μ L hm (max 0 C) (le_max_left _ _)
    ((ae_restrict_mem hO.measurableSet).mono fun x hx =>
      (hC x (subset_closure hx)).trans (le_max_right _ _))
  exact ⟨M₀, hM⟩

/-- The smooth-coefficient differential expression and the actual closed
operator have the same zeroth read on the entire source. -/
private theorem closedReadOnSameDenseCore
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U O : Set V4} (hO : IsOpen O) (hCompact : IsCompact (closure O))
    (hOU : closure O ⊆ U) :
    let μ := (volume : Measure V4).restrict O;
    ∀ (core : Set X) (hCore : Dense core)
      (readZ readD : X →L[ℝ] Lp F 2 μ) (readI : Fin 4 → X →L[ℝ] Lp F 2 μ)
      (Cz : V4 → F →L[ℝ] F) (Ci : Fin 4 → V4 → F →L[ℝ] F),
      ContDiffOn ℝ ∞ Cz U → (∀ i, ContDiffOn ℝ ∞ (Ci i) U) →
      (∀ x ∈ core, (fun p => readD x p) =ᵐ[μ]
        fun p => Cz p (readZ x p) + ∑ i, Ci i p (readI i x p)) →
      ∀ x : X, (fun p => readD x p) =ᵐ[μ]
        fun p => Cz p (readZ x p) + ∑ i, Ci i p (readI i x p) := by
  intro μ core hCore readZ readD readI Cz Ci hCz hCi hOnCore
  obtain ⟨Z, hZ⟩ := localSmoothFieldLpMap hO hCompact hOU Cz hCz
  have hi (i : Fin 4) := localSmoothFieldLpMap hO hCompact hOU (Ci i) (hCi i)
  choose G hG using hi
  let expression := Z.comp readZ + ∑ i, (G i).comp (readI i)
  have hExpression (x : X) : (fun p => expression x p) =ᵐ[μ]
      fun p => Cz p (readZ x p) + ∑ i, Ci i p (readI i x p) := by
    have hsum := Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 => G i (readI i x))
    have hG' := ae_all_iff.mpr fun i => hG i (readI i x)
    filter_upwards [Lp.coeFn_add (Z (readZ x)) (∑ i, G i (readI i x)),
      hZ (readZ x), hsum, hG'] with p hp hz hs hg
    change (Z (readZ x) + ∑ i, G i (readI i x)) p = _
    rw [hp, Pi.add_apply, hz, hs, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hg i
  have eq : readD = expression := by
    apply ContinuousLinearMap.ext_on (hCore.mono Submodule.subset_span)
    intro x hx
    apply Lp.ext
    exact (hOnCore x hx).trans (hExpression x).symm
  rw [eq]
  exact hExpression

end ClosedOrdinaryRead

run_cmd recordBoundary "ACTUAL_SMOOTH_COEFFICIENTS_AND_CLOSED_DENSE_EXTENSION"

section FixedFrameProducts

private abbrev ChartValue (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev ChartArray (r : ℕ) (U : Set (Model 4)) :=
  List (Fin 4) → Lp (ChartValue r) 2 ((volume : Measure (Model 4)).restrict U)

private abbrev ChartWeak (r : ℕ) (U : Set (Model 4)) (k : ℕ) (a : ChartArray r U) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : Model 4 → ChartValue r, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U →
      (∫ x, inner ℝ (a (i :: word) x) (v x) ∂((volume : Measure (Model 4)).restrict U)) =
        -(∫ x, inner ℝ (a word x) (fderiv ℝ v x (EuclideanSpace.single i 1))
          ∂((volume : Measure (Model 4)).restrict U))

private abbrev ChartMass {r : ℕ} {U : Set (Model 4)} (k : ℕ) (a : ChartArray r U) : ℝ :=
  ∑ n : Fin (k+1), ∑ w : Fin n.val → Fin 4, ‖a (List.ofFn w)‖

/-- In the actual fixed unitary coefficient frame the bracket at all points is
one bilinear map. This is the zeroth value of the inherited ordered-jet
calculation, with the derivative and the Christoffel terms kept. -/
private theorem fixedFrameOrderedHessianDifference
    (r : ℕ) (U : Set (Model 4)) (hU : IsOpen U) (R R' : ℝ) (hR' : 0 < R') (hRR' : R' < R)
    (hBall : Metric.closedBall (0 : Model 4) R ⊆ U ∩
      {z : Model 4 | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (g : Fin 4 → Fin 4 → Model 4 → ℝ)
    (B : Fin 4 → Model 4 → ChartValue r →L[ℝ] ChartValue r)
    (Γ : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    (hΓ : ∀ i j p, ContDiffOn ℝ ∞ (Γ i j p) U)
    (T : ChartValue r →L[ℝ] ChartValue r →L[ℝ] ChartValue r)
    (s m : ℕ) (hs : 4 ≤ s) (hm : m + 1 ≤ s) :
    let outer := Metric.ball (0 : Model 4) R;
    let innerBall := Metric.ball (0 : Model 4) R';
    ∃ D > (0 : ℝ), ∀ (a : Fin 4 → ChartArray r outer) (u : ChartArray r outer),
      (∀ i, ChartWeak r outer s (a i)) → ChartWeak r outer (m + 1) u →
      let c0 := fun j z => T (a j [] z) (u [] z);
      let c1 := fun i j z => T (a j [i] z) (u [] z) + T (a j [] z) (u [i] z);
      let diff := fun z =>
        -(∑ i : Fin 4, ∑ j : Fin 4, g i j z •
          (c1 i j z + B i z (c0 j z) + T (a i [] z) (u [j] z + B j z (u [] z)) +
            T (a i [] z) (c0 j z) - ∑ p : Fin 4, Γ i j p z • c0 p z));
      ∃ out : ChartArray r innerBall,
        ChartWeak r innerBall m out ∧
        (fun z => out [] z) =ᵐ[(volume : Measure (Model 4)).restrict innerBall] diff ∧
        ∀ word, word.length ≤ m →
          let MA := ∑ i, ChartMass s (a i);
          ‖out word‖ ≤ D * (MA + MA^2) * ChartMass (m + 1) u := by
  intro outer innerBall
  let R₁ := (R + R') / 2
  have hR'₁ : R' < R₁ := by dsimp [R₁]; linarith
  have hR₁R : R₁ < R := by dsimp [R₁]; linarith
  obtain ⟨D, hD, hProducts⟩ :=
    OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets.the_same_two_first_order_and_all_lower_connection_terms_have_their_ordered_weak_jets
      r U 0 R R₁ R' hU hR' hR'₁ hR₁R hBall g B Γ hG hB hΓ T s m hs hm
  refine ⟨D, hD, ?_⟩
  intro a u ha hu c0 c1 diff
  obtain ⟨out, hWeak, hActual, hBound⟩ := hProducts a u ha hu
  refine ⟨out, hWeak, ?_, ?_⟩
  · refine (hActual [] (by simp)).trans ?_
    apply EventuallyEq.of_eq
    funext z
    simp only [List.foldr_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.nil_append, _root_.smul_apply, ContinuousLinearMap.id_apply, map_add]
    change -(∑ i : Fin 4, ∑ j : Fin 4, g i j z • _) = diff z
    dsimp only [diff, c0, c1]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    rw [map_add]
    abel
  · intro word hw
    have h := hBound word.length word.get hw
    simpa only [List.ofFn_get] using h

end FixedFrameProducts

run_cmd recordBoundary "SAME_ORDERED_WEAK_HESSIAN_DIFFERENCE_FORMULA"

section SameAffineChart

set_option linter.style.haveILetI false in
private theorem ordinaryAffineLocalDiffeo
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4),
      let c := extChartAt (𝓡 4) a;
      let coord := fun z : Model 4 => c a + L z;
      let qMap := fun z : Model 4 => c.symm (coord z);
      ∃ e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G),
        (e : Model 4 → ASDGeometry.Complement G) = qMap ∧
        ∀ z : Model 4, coord z ∈ c.target →
          z ∈ e.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ e z ∧
            ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm (e z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a L c coord qMap
  let chart := chartAt (Model 4) a
  let aff := L.toHomeomorph.trans (Homeomorph.addLeft (c a))
  let e := aff.toOpenPartialHomeomorph.trans chart.symm
  have hEval : (e : Model 4 → ASDGeometry.Complement G) = qMap := by
    funext x
    change chart.symm (coord x) = c.symm (coord x)
    rw [show (c.symm : Model 4 → ASDGeometry.Complement G) = chart.symm by
      rw [extChartAt_coe_symm]
      rfl]
  refine ⟨e, hEval, ?_⟩
  intro x hx
  have hx' : coord x ∈ chart.target := by
    have h := hx
    change coord x ∈ (extChartAt (𝓡 4) a).target at h
    rw [extChartAt_target] at h
    change coord x ∈ id ⁻¹' chart.target ∩ range id at h
    exact h.1
  have hSource : x ∈ e.source := by
    change x ∈ aff.toOpenPartialHomeomorph.source ∩
       (aff.toOpenPartialHomeomorph : Model 4 → Model 4) ⁻¹' chart.symm.source
    exact ⟨by simp, hx'⟩
  refine ⟨hSource, ?_, ?_⟩
  · rw [hEval]
    have ha : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a (coord x) hx).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hx)).comp x ha.contMDiff.contMDiffAt
  · have heinv : (e.symm : ASDGeometry.Complement G → Model 4) =
        fun y => L.symm (c y - c a) := by
      funext y
      change L.symm (-(c a) + chart y) = _
      simp only [sub_eq_add_neg]
      congr 1
      rw [add_comm]
      rfl
    rw [heinv]
    have hp : e x ∈ c.source := by
      rw [hEval]
      exact c.map_target hx
    have hp' : e x ∈ chart.source := by
      simpa only [c, chart, extChartAt_source] using hp
    have hChart : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ c (e x) :=
      ((contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := a)) _ hp').contMDiffAt
        (chart.open_source.mem_nhds hp')
    exact L.symm.contDiff.contMDiff.contMDiffAt.comp (e x) (hChart.sub contMDiffAt_const)

/- The constant chart direction is an actual smooth tangent field near the
point, with a global smooth representative for the native jet evaluation. -/
set_option linter.style.haveILetI false in
private theorem globalSmoothFieldInSameLocalDirection
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
      (U : Set (Model 4)) (hU : IsOpen U) (hs : U ⊆ e.source)
      (he : ∀ z ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e z)
      (hei : ∀ z ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm (e z))
      (z : Model 4) (hz : z ∈ U) (v : Model 4),
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) ∧
        ∀ᶠ x in 𝓝 z, X (e x) = mfderiv (𝓡 4) (𝓡 4) e x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro e U hU hs he hei z hz v
  let W := e '' U
  have hW : IsOpen W := e.isOpen_image_of_subset_source hU hs
  let Z : CovariantSobolev.VectorField (n := 4) (M := Model 4) :=
    fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) (Model 4))) := by
    intro x
    apply (contMDiffAt_section x).mpr
    simp only [trivializationAt_model_space_apply]
    exact (contMDiffAt_const (c := v) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (fun _ : Model 4 => v) x)
  let X₀ := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) e.symm Z
  have hSmooth : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,X₀ q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) W := by
    rintro q ⟨x, hx, rfl⟩
    have ha : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e (e.symm (e x)) := by
      rw [e.left_inv (hs hx)]
      exact he x hx
    have hb := original_smooth_local_coordinate_mfderiv_invertible e.symm (e x)
      (e.map_source (hs hx)) (hei x hx) ha
    exact ((hZ _).mpullback_vectorField_preimage (hei x hx) hb (by simp)).contMDiffWithinAt
  obtain ⟨X, hX, hGerm⟩ := original_local_smooth_section_has_global_germ
    (F := Model 4) (V := TangentSpace (𝓡 4) (M := ASDGeometry.Complement G))
    W hW (e z) ⟨z, hz, rfl⟩ X₀ hSmooth
  refine ⟨X, hX, ?_⟩
  have hNear : ∀ᶠ q in 𝓝 (e z), X q = X₀ q := hGerm
  have hComp : ∀ᶠ x in 𝓝 z, X (e x) = X₀ (e x) :=
    (he z hz).continuousAt.tendsto.eventually hNear
  filter_upwards [hComp, hU.mem_nhds hz] with x hEq hx
  change X (e x) = X₀ (e x) at hEq
  rw [hEq]
  have hback : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e (e.symm (e x)) := by
    rw [e.left_inv (hs hx)]
    exact he x hx
  have hInv := original_smooth_local_coordinate_mfderiv_invertible
    e.symm (e x) (e.map_source (hs hx)) (hei x hx) hback
  have hleft : (e.symm : ASDGeometry.Complement G → Model 4) ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds (hs hx)] with y hy
    exact e.left_inv hy
  have hd := hleft.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp x ((hei x hx).mdifferentiableAt (by simp))
    ((he x hx).mdifferentiableAt (by simp))] at hd
  rw [show X₀ (e x) = _root_.VectorField.mpullback (𝓡 4) (𝓡 4) e.symm Z (e x) from rfl,
    _root_.VectorField.mpullback_apply]
  apply hInv.inverse_apply_eq.mpr
  have hval := congrArg (fun L => L (Z x)) hd
  have hZval : (show Model 4 from Z (e.symm (e x))) = (show Model 4 from Z x) :=
    congrArg (fun y => (show Model 4 from Z y)) (e.left_inv (hs hx))
  change (show Model 4 from Z (e.symm (e x))) = _
  rw [hZval]
  simpa [mfderiv_id, tangentSpaceCast] using hval.symm

end SameAffineChart

run_cmd recordBoundary "ACTUAL_AFFINE_CHART_TANGENT_GERMS"

section ActualTransportedScalarSlot

set_option linter.style.haveILetI false in
private theorem actualEndFrameComm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side z hz;
      ∀ t v : ASDAdjoint.Fiber E q,
      originalActualAdjointEndCoefficient E side q (originalAdjointCommutator (E.Fiber q) t v) =
        originalModelCommutatorBilinear (originalActualAdjointEndCoefficient E side q t)
          (originalActualAdjointEndCoefficient E side q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side z hz q t v
  obtain ⟨C, hC⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E side z hz
  have hEval (a : ASDAdjoint.Fiber E q) : originalActualAdjointEndCoefficient E side q a = C a := by
    unfold originalActualAdjointEndCoefficient
    rw [← hC a]
    exact original_model_adjoint_coefficient_retraction_full_value (C a)
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
    cases side
    · exact E.inner_end ⟨ep, rfl⟩
    · exact E.outer_end ⟨ep, rfl⟩
  obtain ⟨U, hU⟩ := original_actual_end_framing_is_unitary E side z hz
  have hu (x : SU2Model) : U.symm x =
      (if side then E.outer.symmL ℂ q.val x else E.inner.symmL ℂ q.val x) := by
    have hc : ASDReference.endCoefficient E side q (U.symm x) = x :=
      (hU (U.symm x)).symm.trans (U.apply_symm_apply x)
    have h := original_actual_end_framing_inverse_value E side q hbase (U.symm x)
    rw [hc] at h
    exact h.symm
  have hc (a : ASDAdjoint.Fiber E q) (x : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd _ (C a) x =
        U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm x)) := by
    rw [hC a, original_actual_endomorphism_coefficient_full_value E side q hbase a x, ← hu, hU]
  rw [hEval, hEval, hEval]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change ASDAdjoint.AdjointFiber.toEnd _ (C _) x =
    ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear _ _) x
  rw [hc, originalModelCommutatorBilinear_full_value]
  change U (ASDAdjoint.AdjointFiber.toEnd _ t (ASDAdjoint.AdjointFiber.toEnd _ v (U.symm x)) -
      ASDAdjoint.AdjointFiber.toEnd _ v (ASDAdjoint.AdjointFiber.toEnd _ t (U.symm x))) =
    ASDAdjoint.AdjointFiber.toEnd _ (C t) (ASDAdjoint.AdjointFiber.toEnd _ (C v) x) -
      ASDAdjoint.AdjointFiber.toEnd _ (C v) (ASDAdjoint.AdjointFiber.toEnd _ (C t) x)
  simp only [hc, map_sub, LinearIsometryEquiv.symm_apply_apply]

set_option linter.style.haveILetI false in
private theorem actualFixedScalarFrameSmoothAt
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet)
      (T : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
        (fun x => (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ x (T x 0)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq T hT
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let f := fun x => (⟨x,T x 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
  have hf := (original_smooth_scalar_tensor_section E J T hT).contMDiffAt (x := q)
  have ht : f q ∈ t.source := t.mem_source.mpr hq
  have htr := ((t.contMDiffAt_iff (n := ∞) ht).mp hf).2
  refine htr.congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds hq] with x hx
  exact t.continuousLinearMapAt_apply_of_mem ℝ hx _

end ActualTransportedScalarSlot

run_cmd recordBoundary "ACTUAL_END_UNITARY_BRACKET_AND_FIXED_SCALAR_FRAME"

section FirstReferenceRead

set_option linter.style.haveILetI false in
private theorem transportedFirstReferenceInSameFrame
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let ad := ASDAdjoint.AdjointModel;
    let Dref := S.nativeAdjoint;
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let V := Model 4;
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
    let b := stdOrthonormalBasis ℝ ad;
    let d := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ);
    let T0 := ASDAdjoint.CovariantTensor E 0;
    ∀ (side : Bool) (region : Set P), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
      f.source = region → Set.MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
    ∀ (a : P) (qMap : V → P) (U : Set V), IsOpen U →
      (∀ x ∈ U, ContMDiffAt 𝓘(ℝ,V) (𝓡 4) ∞ qMap x) →
      (∀ x ∈ U, qMap x ∈ region) →
    let frame := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let fibre := fun (x : V) => frame.continuousLinearMapAt ℝ (qMap x);
    let read := fun (T : T0) (x : V) => b.repr (fibre x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) => mfderiv 𝓘(ℝ,V) (𝓡 4) qMap x (d i);
    let pull := fun (T : T0) => originalActualAdjointTensorPullback E J side f T;
    let qback := fun (x : V) => (originalActualAdjointEndCoefficientLinear E side (qMap x)).inverse;
    let coeff := fun (x : V) => originalActualAdjointEndCoefficientLinear E side (f (qMap x));
    (∀ x ∈ U, qMap x ∈ frame.baseSet) →
    ∀ (B : Fin 4 → V → F →L[ℝ] F),
      (∀ T : T0, CovariantSobolev.SmoothTensor ad T → ∀ x ∈ U, ∀ i,
        b.repr (fibre x (CovariantSobolev.jetAt ad S.metricData.metric Dref.val T 1 (qMap x)
          (fun _ => dir x i))) = fderiv ℝ (read T) x (d i) + B i x (read T x)) →
    ∀ (T : T0), CovariantSobolev.SmoothTensor ad T → ∀ x ∈ U,
      ContDiffAt ℝ ∞ (read (pull T)) x ∧
      ∀ i : Fin 4,
        b.repr (fibre x (qback x (coeff x (Dref.val (fun q => T q 0) (f (qMap x))
          (mfderiv (𝓡 4) (𝓡 4) f (qMap x) (dir x i)))))) =
          fderiv ℝ (read (pull T)) x (d i) + B i x (read (pull T) x) := by
  classical
  intro G P E J ad Dref
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro V F b d T0 side region hRegion hRead shift hShift f hSource hMaps hF hFi hFwd
    a qMap U hU hQ hQU frame fibre read dir pull qback coeff hBase B hB T hT x hx
  let q := qMap x
  have hq : q ∈ region := hQU x hx
  obtain ⟨bump, _, hbump⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
      (hRegion.mem_nhds hq)
  let s : T0 := fun y => bump y • pull T y
  have hs : CovariantSobolev.SmoothTensor ad s :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth E J side region
      hRegion hRead f hSource hMaps hF hFi bump bump.contMDiff hbump T hT
  have hNear : ∀ᶠ y in 𝓝 q, s y = pull T y := by
    filter_upwards [bump.eventuallyEq_one] with y hy
    change bump y • pull T y = pull T y
    rw [show bump y = (1 : ℝ) from hy]
    apply ContinuousMultilinearMap.ext
    intro v
    exact one_smul ℝ (pull T y v)
  have hReadNear : read s =ᶠ[𝓝 x] read (pull T) := by
    filter_upwards [(hQ x hx).continuousAt.tendsto.eventually hNear] with y hy
    change b.repr (fibre y (s (qMap y) 0)) = b.repr (fibre y (pull T (qMap y) 0))
    rw [hy]
  have hsRead : ContDiffAt ℝ ∞ (read s) x := by
    have hv := actualFixedScalarFrameSmoothAt E J a q (hBase x hx) s hs
    exact (b.repr.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x
      (hv.comp x (hQ x hx))).contDiffAt
  refine ⟨hsRead.congr_of_eventuallyEq hReadNear.symm, ?_⟩
  intro i
  have hEndGerm :
      (fun y => originalActualAdjointEndCoefficient E side (f y) (T (f y) 0)) =ᶠ[𝓝 q]
        fun y => originalActualAdjointEndCoefficient E side y (s y 0) := by
    filter_upwards [hRegion.mem_nhds hq, hNear] with y hy hsEq
    obtain ⟨z, hz, _, hzEq⟩ := (hRead y).mp hy
    rw [hsEq, ← hzEq]
    let y₀ := ASDGeometry.endPoint G side z hz
    calc
      _ = originalActualAdjointEndCoefficient E side (f y₀)
          (T (f y₀) (fun i : Fin 0 => mfderiv (𝓡 4) (𝓡 4) f y₀
            ((0 : Fin 0 → TangentSpace (𝓡 4) y₀) i))) :=
        congrArg (fun v => originalActualAdjointEndCoefficient E side (f y₀) (T (f y₀) v))
          (Subsingleton.elim _ _)
      _ = _ := (original_actual_adjoint_tensor_pullback_end_coefficient E J side f T z hz 0).symm
  have hSmF : ∀ y ∈ region, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f y := by
    intro y hy
    have hyS : y ∈ f.source := hSource.symm ▸ hy
    exact (hF y hyS).contMDiffAt (f.open_source.mem_nhds hyS)
  have hFwd' (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk))
      (h : ASDGeometry.endPoint G side z hz ∈ region) :
      f (ASDGeometry.endPoint G side z hz) =
        ASDGeometry.endPoint G side (originalCylinderTimeShift shift hShift z)
          (original_actual_end_time_shift_preserves_complement G side z hz shift hShift) := by
    obtain ⟨p, hp, ht, hEq⟩ := (hRead _).mp h
    have hInj : Function.Injective (ASDGeometry.openEndMap (d := disk) side) := by
      cases side
      · exact G.innerOpenEnd_openEmbedding.injective
      · exact G.outerOpenEnd_openEmbedding.injective
    have hP : p = z := hInj (congrArg Subtype.val hEq)
    exact hFwd z (hP ▸ ht) hz
  obtain ⟨p, hp, ht, hEq⟩ := (hRead q).mp hq
  have htransport (y : P) (hy : ASDGeometry.endPoint G side p hp = y)
      (hyreg : y ∈ region)
      (hg : (fun y => originalActualAdjointEndCoefficient E side (f y) (T (f y) 0)) =ᶠ[𝓝 y]
        fun y => originalActualAdjointEndCoefficient E side y (s y 0))
      (v : TangentSpace (𝓡 4) y) :
      originalActualAdjointEndCoefficient E side (f y)
        (Dref.val (fun q => T q 0) (f y) (mfderiv (𝓡 4) (𝓡 4) f y v)) =
      originalActualAdjointEndCoefficient E side y (Dref.val (fun q => s q 0) y v) := by
    subst y
    exact original_actual_native_adjoint_time_map_coefficient_naturality E J
      S.boundary S.reference hS.ends Dref side shift hShift f region hRegion hSmF hFwd'
      (fun y => s y 0) (fun y => T y 0)
      (original_smooth_scalar_tensor_section E J s hs)
      (original_smooth_scalar_tensor_section E J T hT) p ht hp hyreg hg v
  have hNat := htransport q hEq hq hEndGerm (dir x i)
  have hInv : (originalActualAdjointEndCoefficientLinear E side q).IsInvertible := by
    rw [← hEq]
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E side p hp
  have hNat' : qback x (coeff x (Dref.val (fun y => T y 0) (f q)
      (mfderiv (𝓡 4) (𝓡 4) f q (dir x i)))) =
      Dref.val (fun y => s y 0) q (dir x i) := by
    apply hInv.inverse_apply_eq.mpr
    exact hNat
  rw [hNat']
  have hChart := hB s hs x hx i
  rw [original_adjoint_scalar_first_native_jet_value,
    hReadNear.fderiv_eq, hReadNear.eq_of_nhds] at hChart
  exact hChart

end FirstReferenceRead

run_cmd recordBoundary "SAME_ACTUAL_REFERENCE_FIRST_SLOT_UNDER_TIME_TRANSLATION"

section SameTranslatedOrdinaryFrame

set_option linter.style.haveILetI false in
private theorem actualTransportedBracket
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    let ad := ASDAdjoint.AdjointModel
    let F := ChartValue (Module.finrank ℝ ad)
    let b := stdOrthonormalBasis ℝ ad
    ∀ (side : Bool) (a q y : ASDGeometry.Complement G),
      (∃ (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
          ASDGeometry.endPoint G side p hp = q) →
      (∃ (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
          ASDGeometry.endPoint G side p hp = y) →
      q ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a).baseSet →
      let frame := (trivializationAt ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
      let T := ((originalActualAdjointEndCoefficientLinear E side q).inverse).comp
        (originalActualAdjointEndCoefficientLinear E side y)
      let R := b.repr.toContinuousLinearMap.comp (frame.comp T)
      let H : F →L[ℝ] F →L[ℝ] F :=
        ContinuousLinearMap.bilinearComp
          (ContinuousLinearMap.comp (ContinuousLinearMap.compL ℝ ad ad F b.repr.toContinuousLinearMap)
            originalModelCommutatorBilinear)
          b.repr.symm.toContinuousLinearMap b.repr.symm.toContinuousLinearMap
      ∀ u v : ASDAdjoint.Fiber E y,
        R (originalAdjointCommutator (E.Fiber y) u v) = H (R u) (R v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro ad F b side a q y hq hy hBase frame T R H U V
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨p', hp', rfl⟩ := hy
  have hInv := original_actual_adjoint_end_coefficient_linear_isInvertible E side p hp
  have hU (v : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p' hp')) :
      originalActualAdjointEndCoefficientLinear E side _ (T v) =
        originalActualAdjointEndCoefficientLinear E side _ v := by
    change (originalActualAdjointEndCoefficientLinear E side (ASDGeometry.endPoint G side p hp))
        ((originalActualAdjointEndCoefficientLinear E side _).inverse
          (originalActualAdjointEndCoefficientLinear E side (ASDGeometry.endPoint G side p' hp') v)) = _
    exact (hInv.inverse_apply_eq.mp rfl).symm
  have hT : T (originalAdjointCommutator (E.Fiber _) U V) =
      originalAdjointCommutator (E.Fiber _) (T U) (T V) := by
    apply hInv.injective
    change originalActualAdjointEndCoefficientLinear E side _ (T _) =
      originalActualAdjointEndCoefficient E side _ (originalAdjointCommutator _ (T U) (T V))
    rw [hU, actualEndFrameComm E side p hp (T U) (T V)]
    change originalActualAdjointEndCoefficient E side _ (originalAdjointCommutator _ U V) = _
    rw [actualEndFrameComm E side p' hp' U V]
    change originalModelCommutatorBilinear
        (originalActualAdjointEndCoefficientLinear E side _ U)
        (originalActualAdjointEndCoefficientLinear E side _ V) =
      originalModelCommutatorBilinear
        (originalActualAdjointEndCoefficientLinear E side _ (T U))
        (originalActualAdjointEndCoefficientLinear E side _ (T V))
    rw [hU, hU]
  change b.repr (frame (T (originalAdjointCommutator _ U V))) =
    H (b.repr (frame (T U))) (b.repr (frame (T V)))
  rw [hT, actualFixedFrameComm E J a _ hBase (T U) (T V)]
  change b.repr (originalModelCommutatorBilinear (frame (T U)) (frame (T V))) =
    b.repr (originalModelCommutatorBilinear (b.repr.symm (b.repr (frame (T U))))
      (b.repr.symm (b.repr (frame (T V)))))
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem ordinaryDirectionSum (v : Model 4) :
    (∑ i, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) = v := by
  convert (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v using 1
  simp [EuclideanSpace.basisFun_apply]

private theorem ordinaryWeightedDifferenceSlot
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : V4 → ℝ} {θ : V4 → F} {x : V4} {di dj : V4}
    (dw : DifferentiableAt ℝ w x) (dθ : DifferentiableAt ℝ θ x) (hw : w x ≠ 0)
    (Bi Bj : F →L[ℝ] F) (ci : F →L[ℝ] F) (cj : V4 → F →L[ℝ] F)
    (dcj : DifferentiableAt ℝ cj x) (Γc : F →L[ℝ] F) :
    (w x)⁻¹ •
      (fderiv ℝ (fun y => cj y (w y • θ y)) x di +
        Bi (cj x (w x • θ x)) - Γc (w x • θ x) +
        ci (fderiv ℝ (fun y => w y • θ y) x dj + Bj (w x • θ x)) +
        ci (cj x (w x • θ x))) =
      let Ai := Bi + ((w x)⁻¹ * fderiv ℝ w x di) • ContinuousLinearMap.id ℝ F
      let Aj := Bj + ((w x)⁻¹ * fderiv ℝ w x dj) • ContinuousLinearMap.id ℝ F
      ci (fderiv ℝ θ x dj) + cj x (fderiv ℝ θ x di) +
        (fderiv ℝ cj x di + Ai.comp (cj x) + ci.comp Aj + ci.comp (cj x) - Γc) (θ x) := by
  have he : (fun y => cj y (w y • θ y)) = fun y => w y • cj y (θ y) :=
    funext fun y => map_smul (cj y) (w y) (θ y)
  rw [he, fderiv_fun_smul dw (dcj.clm_apply dθ), fderiv_clm_apply dcj dθ,
    fderiv_fun_smul dw dθ]
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_sub,
    smul_smul, inv_mul_cancel₀ hw, one_smul]
  abel

end SameTranslatedOrdinaryFrame

run_cmd recordBoundary "TRANSLATED_WEIGHTED_DIFFERENCE_ARITHMETIC"


section SmoothCoreHessian

set_option linter.style.haveILetI false in
private theorem actualTranslatedSmoothScalarDifference
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let ad := ASDAdjoint.AdjointModel;
    let g := S.metricData.metric;
    let Dref := S.nativeAdjoint;
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let V := Model 4;
    let F := ChartValue (Module.finrank ℝ ad);
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let T0 := ASDAdjoint.CovariantTensor E 0;
    ∀ (chart : OpenPartialHomeomorph V P) (U : Set V) (hU : IsOpen U), U ⊆ chart.source →
    (∀ z ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart z) →
    (∀ z ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart z)) →
    ∀ (gV : SmoothMetric (n := 4) V),
      (∀ z ∈ U, ∀ u v : V,
        originalCoverMetricLinear gV z u v =
          g.tensor (chart z) (mfderiv (𝓡 4) (𝓡 4) chart z u)
            (mfderiv (𝓡 4) (𝓡 4) chart z v)) →
    ∀ (R : (z : V) → ASDAdjoint.Fiber E (chart z) →L[ℝ] F)
      (H : F →L[ℝ] F →L[ℝ] F) (B : Fin 4 → V → F →L[ℝ] F),
      (∀ z ∈ U, ∀ u v : ASDAdjoint.Fiber E (chart z),
        R z (originalAdjointCommutator (E.Fiber (chart z)) u v) = H (R z u) (R z v)) →
      (∀ T : T0, CovariantSobolev.SmoothTensor ad T → ∀ z ∈ U,
        ContDiffAt ℝ ∞ (fun y => R y (T (chart y) 0)) z ∧
        ∀ i : Fin 4,
          R z (Dref.val (fun q => T q 0) (chart z) (mfderiv (𝓡 4) (𝓡 4) chart z (d i))) =
            fderiv ℝ (fun y => R y (T (chart y) 0)) z (d i) + B i z (R z (T (chart z) 0))) →
    ∀ (A : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
      CovariantSobolev.SmoothTensor ad A →
    ∀ (w : V → ℝ) (cW : ℝ), 0 < cW →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
      ContDiffOn ℝ ∞ w U → (∀ z ∈ U, 0 < w z) →
      (∀ z ∈ U, S.weight (chart z) = cW * w z) →
    let α := fun (i : Fin 4) (z : V) =>
      R z (A (chart z) (fun _ => mfderiv (𝓡 4) (𝓡 4) chart z (d i)));
    let Γ := fun (i j k : Fin 4) (z : V) =>
      (originalCoverChristoffelLinear gV z (d i) (d j)).ofLp k;
    let Bφ := fun (i : Fin 4) (z : V) =>
      B i z + ((w z)⁻¹ * fderiv ℝ w z (d i)) • ContinuousLinearMap.id ℝ F;
    let inv := fun (i j : Fin 4) (z : V) => (CovariantSobolev.metricGram gV z)⁻¹ i j;
    (∀ i, ContDiffOn ℝ ∞ (α i) U) ∧
    ∀ (T : T0), CovariantSobolev.SmoothTensor ad T →
      let θ := fun z => R z (T (chart z) 0);
      let WT : T0 := fun q => S.weight q • T q;
      let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA WT;
      let ref := scalarNativeDeltaCore E J g S.reference.val.val Dref WT;
      let β := fun j z => H (α j z);
      ∀ z ∈ U, R z ((S.weight (chart z))⁻¹ • (actual (chart z) 0 - ref (chart z) 0)) =
        -(∑ i : Fin 4, ∑ j : Fin 4, inv i j z •
          (H (fderiv ℝ (α j) z (d i)) (θ z) + β j z (fderiv ℝ θ z (d i)) +
            Bφ i z (β j z (θ z)) +
            β i z (fderiv ℝ θ z (d j) + Bφ j z (θ z)) + β i z (β j z (θ z)) -
            ∑ k : Fin 4, Γ i j k z • β k z (θ z))) := by
  classical
  intro G P E J ad g Dref
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro V F d T0 chart U hU hSource hChart hChartInv gV hMetric R H B hComm hD
    A DA hA w cW hcW hWeight hw hwpos hWeightMove α Γ Bφ inv
  have direction (i : Fin 4) (z : V) (hz : z ∈ U) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ x in 𝓝 z, X (chart x) = mfderiv (𝓡 4) (𝓡 4) chart x (d i) := by
    exact globalSmoothFieldInSameLocalDirection G chart U hU hSource hChart hChartInv z hz (d i)
  have hα (i : Fin 4) : ContDiffOn ℝ ∞ (α i) U := by
    intro z hz
    obtain ⟨X, hX, hXg⟩ := direction i z hz
    let a (p : P) := A p (fun _ => X p)
    let AT : T0 := fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (a p)
    have hAT : CovariantSobolev.SmoothTensor ad AT := by
      apply original_scalar_smooth_tensor_of_section E J
      simpa only [AT, ContinuousMultilinearMap.constOfIsEmpty_apply] using
        original_smooth_tensor_evaluated_on_global_fields E J A hA (fun _ => X) (fun _ => hX)
    have hGerm : (fun x => R x (AT (chart x) 0)) =ᶠ[𝓝 z] α i := by
      filter_upwards [hXg] with x hx
      simp [AT, a, α, hx]
    exact ((hD AT hAT z hz).1.congr_of_eventuallyEq hGerm.symm).contDiffWithinAt
  refine ⟨hα, ?_⟩
  intro T hT θ WT actual ref β z hz
  let p := chart z
  let W := fun (y : V) => S.weight (chart y)
  have hdw := ((hw z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hpos := (hwpos z hz).ne'
  have hweightGerm : W =ᶠ[𝓝 z] fun y => cW * w y :=
    (show ∀ᶠ y in 𝓝 z, y ∈ U from hU.mem_nhds hz).mono fun y hy => hWeightMove y hy
  have hdW : DifferentiableAt ℝ W z := (hdw.const_mul cW).congr_of_eventuallyEq
    hweightGerm
  have hposW : W z ≠ 0 := by
    rw [hweightGerm.self_of_nhds]
    exact mul_ne_zero hcW.ne' hpos
  have hDrift (i : Fin 4) :
      (W z)⁻¹ * fderiv ℝ W z (d i) = (w z)⁻¹ * fderiv ℝ w z (d i) := by
    rw [hweightGerm.fderiv_eq, hweightGerm.self_of_nhds, fderiv_const_mul hdw]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_inv_rev]
    field_simp [hpos, hcW.ne']
  have hdθ := (hD T hT z hz).1.differentiableAt (by simp)
  have hWT : CovariantSobolev.SmoothTensor ad WT :=
    original_smooth_scalar_mul_tensor E J S.weight hWeight 0 T hT
  have hΘW : (fun y => R y (WT (chart y) 0)) = fun y => W y • θ y := by
    funext y
    exact (R y).map_smul _ _
  have hDWT := (hD WT hWT z hz).2
  rw [hΘW] at hDWT
  obtain ⟨et, hEtMap⟩ := original_smooth_local_coordinate_mfderiv_invertible chart z (hSource hz)
    (hChart z hz) (hChartInv z hz)
  have hEt (v : V) : et v = mfderiv (𝓡 4) (𝓡 4) chart z v :=
    congrArg (fun L : V →L[ℝ] TangentSpace (𝓡 4) p => L v) hEtMap
  let hess :=
    AdjointHigherCovariantJets.smoothJetTensor E J g
      (ASDAdjoint.addToConnection E S.reference.val.val A) DA WT hWT 2 p -
    AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref WT hWT 2 p
  have hHess (v : Fin 2 → TangentSpace (𝓡 4) p) :
      hess v = CovariantSobolev.jetAt ad g DA.val WT 2 p v -
        CovariantSobolev.jetAt ad g Dref.val WT 2 p v := by
    simp only [hess, sub_apply, AdjointHigherCovariantJets.smoothJetTensor_full_value]
    rfl
  have hPull (X : CovariantSobolev.VectorField (n := 4) (M := P)) (i : Fin 4)
      (hX : ∀ᶠ y in 𝓝 z, X (chart y) = mfderiv (𝓡 4) (𝓡 4) chart y (d i)) :
      (fun y => NormedSpace.fromTangentSpace (𝕜 := ℝ) y
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) chart X y)) =ᶠ[𝓝 z] fun _ => d i := by
    filter_upwards [hX, hU.mem_nhds hz] with y hXy hy
    have hyInv := original_smooth_local_coordinate_mfderiv_invertible chart y
      (hSource hy) (hChart y hy) (hChartInv y hy)
    rw [_root_.VectorField.mpullback_apply, hXy, hyInv.inverse_apply_eq.mpr rfl]
    rfl
  have hSlot (i j : Fin 4) :
      (W z)⁻¹ • R z (hess ![et (d i), et (d j)]) =
        H (fderiv ℝ (α j) z (d i)) (θ z) + β j z (fderiv ℝ θ z (d i)) +
          Bφ i z (β j z (θ z)) +
          β i z (fderiv ℝ θ z (d j) + Bφ j z (θ z)) + β i z (β j z (θ z)) -
          ∑ k : Fin 4, Γ i j k z • β k z (θ z) := by
    obtain ⟨X, hX, hXg⟩ := direction i z hz
    obtain ⟨Y, hY, hYg⟩ := direction j z hz
    have hXi : X p = et (d i) := hXg.self_of_nhds.trans (hEt (d i)).symm
    have hYj : Y p = et (d j) := hYg.self_of_nhds.trans (hEt (d j)).symm
    let γ := originalCoverChristoffelLinear gV z (d i) (d j)
    let LC := CovariantSobolev.leviCivitaFormula g Y X
    have hLC := original_native_levi_civita_pullback gV g chart U hU z hz (hChart z hz)
      (fun x hx => original_smooth_local_coordinate_mfderiv_invertible chart x (hSource hx)
        (hChart x hx) (hChartInv x hx))
      (fun x hx u v => (original_cover_metric_linear_value gV x _ _).symm.trans
        (hMetric x hx _ _))
      X Y (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
    have hΓc : NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) chart LC z) = γ := by
      change _ = originalCoverChristoffelLinear gV z (d i) (d j)
      have hXc : NormedSpace.fromTangentSpace (𝕜 := ℝ) z
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) chart X z) = d i :=
        (hPull X i hXg).self_of_nhds
      have hYc : NormedSpace.fromTangentSpace (𝕜 := ℝ) z
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) chart Y z) = d j :=
        (hPull Y j hYg).self_of_nhds
      rw [← hLC, original_model_levi_civita_derivative_add_christoffel,
        (hPull Y j hYg).fderiv_eq, hXc, hYc, original_cover_christoffel_linear_value]
      simp
    have hLCnative : LC p = et γ := by
      change (mfderiv (𝓡 4) (𝓡 4) chart z).inverse (LC p) = γ at hΓc
      have hv : LC p = mfderiv (𝓡 4) (𝓡 4) chart z γ :=
        (original_smooth_local_coordinate_mfderiv_invertible chart z (hSource hz)
          (hChart z hz) (hChartInv z hz)).inverse_apply_eq.mp hΓc
      exact hv.trans (hEt γ).symm
    let Q : V →L[ℝ] F := (R z).comp
      (continuousMultilinearCurryFin1 ℝ V (ASDAdjoint.Fiber E p)
        ((A p).compContinuousLinearMap (fun _ : Fin 1 => et.toContinuousLinearMap)))
    have hQ (v : V) : Q v = R z (A p (fun _ => et v)) := rfl
    have hChrCoeff : H (Q γ) = ∑ k : Fin 4, Γ i j k z • β k z := by
      conv_lhs => rw [(ordinaryDirectionSum γ).symm]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hQ, hEt]
    let τ (q : P) := originalAdjointCommutator (E.Fiber q) (A q (fun _ => Y q)) (WT q 0)
    let τT : T0 := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (τ q)
    have hτ : ASDAdjoint.SmoothSection E J τ :=
      original_native_smooth_adjoint_commutator_is_smooth E J _ _
        (original_smooth_tensor_evaluated_on_global_fields E J A hA (fun _ => Y) (fun _ => hY))
        (original_smooth_scalar_tensor_section E J WT hWT)
    have hτT : CovariantSobolev.SmoothTensor ad τT := by
      apply original_scalar_smooth_tensor_of_section E J
      simpa [τT, ContinuousMultilinearMap.constOfIsEmpty_apply] using hτ
    have hτg : (fun y => R y (τT (chart y) 0)) =ᶠ[𝓝 z] fun y => β j y (W y • θ y) := by
      filter_upwards [hYg, hU.mem_nhds hz] with y hy hyU
      change R y (originalAdjointCommutator (E.Fiber (chart y))
        (A (chart y) (fun _ => Y (chart y))) (WT (chart y) 0)) = _
      rw [hComm y hyU, hy]
      change β j y (R y (WT (chart y) 0)) = _
      rw [congrFun hΘW y]
    have hDτ := (hD τT hτT z hz).2 i
    have hτz : R z (τT (chart z) 0) = β j z (W z • θ z) := hτg.self_of_nhds
    rw [hτg.fderiv_eq, hτz] at hDτ
    have hDiff := original_actual_scalar_second_native_jet_connection_difference_value E J g
      S.reference.val.val Dref A DA WT hWT X Y hX hY p
    have hLCvalue : CovariantSobolev.leviCivitaFormula g Y X p = et γ := hLCnative
    have hCommValue (u v : ASDAdjoint.Fiber E p) :
        R z (originalAdjointCommutator (E.Fiber p) u v) = H (R z u) (R z v) :=
      hComm z hz u v
    rw [hHess, ← hXi, ← hYj, hDiff, hXi, hYj, hLCvalue]
    simp only [map_sub, map_add, hCommValue]
    rw [← hQ γ, hChrCoeff]
    simp only [hEt]
    change (W z)⁻¹ • (R z (Dref.val τ p (mfderiv (𝓡 4) (𝓡 4) chart z (d i))) +
      β i z (R z (Dref.val (fun q => WT q 0) p (mfderiv (𝓡 4) (𝓡 4) chart z (d j)))) +
      β i z (β j z (R z (WT p 0))) - _) = _
    rw [show (fun q => τT q 0) = τ from rfl] at hDτ
    rw [hDτ, hDWT j, congrFun hΘW z, _root_.sum_apply]
    have hdα := ((hα j z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hdβ := H.differentiableAt.comp z hdα
    have hWeighted := ordinaryWeightedDifferenceSlot (di := d i) (dj := d j) hdW hdθ hposW (B i z) (B j z)
      (β i z) (β j) hdβ (∑ k : Fin 4, Γ i j k z • β k z)
    dsimp only at hWeighted
    rw [hDrift i, hDrift j] at hWeighted
    have dβ : fderiv ℝ (β j) z (d i) = H (fderiv ℝ (α j) z (d i)) := by
      change fderiv ℝ (H ∘ α j) z (d i) = _
      rw [fderiv_comp z H.differentiableAt hdα, H.fderiv, ContinuousLinearMap.comp_apply]
    rw [dβ] at hWeighted
    calc
      _ = (W z)⁻¹ •
          (fderiv ℝ (fun y => β j y (W y • θ y)) z (d i) +
            B i z (β j z (W z • θ z)) -
            (∑ k : Fin 4, Γ i j k z • β k z) (W z • θ z) +
            β i z (fderiv ℝ (fun y => W y • θ y) z (d j) + B j z (W z • θ z)) +
            β i z (β j z (W z • θ z))) := by congr 1; simp only [_root_.sum_apply]; abel
      _ = _ := by
        rw [hWeighted]
        simp only [Bφ, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
          _root_.sum_apply, smul_apply, map_add]
        abel
  have hNative :
      actual p 0 - ref p 0 =
        -(∑ i, ∑ j, (CovariantSobolev.metricGram g p)⁻¹ i j •
          hess ![CovariantSobolev.tangentFrame p i, CovariantSobolev.tangentFrame p j]) := by
    change -(∑ i, ∑ j, (CovariantSobolev.metricGram g p)⁻¹ i j •
        CovariantSobolev.jetAt ad g DA.val WT 2 p
          ![CovariantSobolev.tangentFrame p i, CovariantSobolev.tangentFrame p j]) -
      -(∑ i, ∑ j, (CovariantSobolev.metricGram g p)⁻¹ i j •
        CovariantSobolev.jetAt ad g Dref.val WT 2 p
          ![CovariantSobolev.tangentFrame p i, CovariantSobolev.tangentFrame p j]) = _
    simp only [hHess, smul_sub, Finset.sum_sub_distrib]
    abel
  have traceMetric (u v : V) :
      originalCoverMetricLinear gV z u v = g.tensor p (et u) (et v) :=
    (hMetric z hz u v).trans
      (congrArg₂ (fun v₁ v₂ : TangentSpace (𝓡 4) p => g.tensor p v₁ v₂)
        (hEt u).symm (hEt v).symm)
  have hTrace := trace_through_cover g gV p z et traceMetric hess
  change R z ((W z)⁻¹ • (actual p 0 - ref p 0)) = _
  rw [hNative]
  calc
    _ = R z ((W z)⁻¹ • (-(∑ i, ∑ j, (CovariantSobolev.metricGram gV z)⁻¹ i j •
        hess ![et (d i), et (d j)]))) :=
      congrArg (fun a : ASDAdjoint.Fiber E p => R z ((W z)⁻¹ • (-a))) hTrace
    _ = _ := by
      simp only [map_smul, map_neg, map_sum, smul_neg, Finset.smul_sum, inv]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_comm ((W z)⁻¹) ((CovariantSobolev.metricGram gV z)⁻¹ i j), hSlot i j]

end SmoothCoreHessian

run_cmd recordBoundary "ACTUAL_TRANSLATED_SMOOTH_SCALAR_HESSIAN_AND_METRIC_TRACE"


private theorem ordinarySmoothDirectional {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} (hU : IsOpen U) {a : V4 → F} (ha : ContDiffOn ℝ ∞ a U) (v : V4) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x v) U := by
  refine ((ha.fderivWithin hU.uniqueDiffOn (by simp)).clm_apply (contDiffOn_const (c := v))).congr ?_
  intro x hx
  rw [fderivWithin_of_isOpen hU hx]

private theorem firstReadArray {r : ℕ} {O : Set V4}
    (Z : Lp (ChartValue r) 2 ((volume : Measure V4).restrict O))
    (D : Fin 4 → Lp (ChartValue r) 2 ((volume : Measure V4).restrict O))
    (hD : ∀ i (v : V4 → ChartValue r), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      (∫ x, inner ℝ (D i x) (v x) ∂((volume : Measure V4).restrict O)) =
      -(∫ x, inner ℝ (Z x) (fderiv ℝ v x (EuclideanSpace.single i 1)) ∂((volume : Measure V4).restrict O))) :
    ∃ a : ChartArray r O, ChartWeak r O 1 a ∧ a [] = Z ∧ ∀ i, a [i] = D i := by
  let a : ChartArray r O := fun w =>
    match w with
    | [] => Z
    | [i] => D i
    | _ :: _ :: _ => 0
  refine ⟨a, ?_, rfl, fun _ => rfl⟩
  intro word i hw v hv
  have hnil : word = [] := List.length_eq_zero_iff.mp (by omega)
  subst word
  exact hD i v hv.1 hv.2.1 hv.2.2

private theorem ordinaryFirstOrderGrouping {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 4 → F →L[ℝ] F)
    (C : Fin 4 → F →L[ℝ] F) (u : F) (du : Fin 4 → F) :
    (-(∑ i : Fin 4, ∑ j : Fin 4, g i j • Z i j)) u +
      ∑ k, (-(∑ j, g k j • C j) - ∑ i, g i k • C i) (du k) =
        -(∑ i : Fin 4, ∑ j : Fin 4, g i j • (Z i j u + C j (du i) + C i (du j))) := by
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply, Finset.sum_apply,
    ContinuousLinearMap.smul_apply, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin 4 => g i j • C i (du j))]
  abel

theorem the_actual_ordinary_transported_hessian_difference_is_the_same_closed_operator_on_its_weak_jets :
    the_actual_ordinary_transported_hessian_difference_is_the_same_closed_operator_on_its_weak_jetsExpected := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad endMap hGeom reducible hRegular Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan hFrames region readTime hOpenReg hRegion hTime
    e a₀ Uend hOpenEnd ha₀ hEndSub V c U d vol r Tensor F I Coeff b slot Z val W iter
    L Uhat O coord qMap jac ρ Ω ΩO flat phys hUhat hO hCompact hClosure hCoordU hOpenΩ hΩEnd
    hρ hρpos hMap hReadTime w s T0 E0 Z0 val0 fiber read0 dir Mat gram ginv grad
    Osmall hSmall hSmallCompact hSmallClosure hBalls gV B H hGramPos hGram hB hH hHval hBval
    Γ Bφ mass small C2 jet2 Jet0 Jet2 Native hs m hm
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  have hSmallO : Osmall ⊆ O := subset_closure.trans hSmallClosure
  have hTargetChart (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target := (hCoordU hz).1
  have hBase (z : V) (hz : z ∈ Uhat) :
      qMap z ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a₀).baseSet := (hCoordU hz).2
  have hqRegion (z : V) (hz : z ∈ Uhat) : qMap z ∈ region e := by
    apply hEndSub
    apply hΩEnd
    exact ⟨c.map_target (hTargetChart z hz), z, hz, (c.right_inv (hTargetChart z hz)).symm⟩
  obtain ⟨rawChart, hRawChart, hRawData⟩ := ordinaryAffineLocalDiffeo G a₀ L
  let pchart := rawChart.toPartialEquiv.copy qMap hRawChart rawChart.symm rfl rawChart.source rfl rawChart.target rfl
  let chart := rawChart.replacePartialEquiv pchart (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : chart = rawChart := rawChart.replacePartialEquiv_eq_self _ _
  have hChart (z : V) (hz : z ∈ Uhat) :
      z ∈ chart.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart z ∧
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart z) := by
    rw [hChartEq]
    exact hRawData z (hTargetChart z hz)
  have hqSmooth (z : V) (hz : z ∈ Uhat) : ContMDiffAt 𝓘(ℝ,V) (𝓡 4) ∞ qMap z :=
    (hChart z hz).2.1
  let H₀ : F →L[ℝ] F →L[ℝ] F :=
    ContinuousLinearMap.bilinearComp
      (ContinuousLinearMap.comp (ContinuousLinearMap.compL ℝ ad ad F b.repr.toContinuousLinearMap)
        originalModelCommutatorBilinear)
      b.repr.symm.toContinuousLinearMap b.repr.symm.toContinuousLinearMap
  have hHEq (z : V) (hz : z ∈ Uhat) : H z = H₀ := by
    as_aux_lemma =>
      let e₀ := (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearEquivAt ℝ (qMap z) (hBase z hz)
      have he₀ : (e₀ : ASDAdjoint.Fiber E (qMap z) →L[ℝ] ad) = fiber z :=
        (trivializationAt ad (ASDAdjoint.Fiber E) a₀).coe_continuousLinearEquivAt_eq' (hBase z hz)
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨a, rfl⟩ := (e₀.trans b.repr.toContinuousLinearEquiv).surjective u
      obtain ⟨t, rfl⟩ := (e₀.trans b.repr.toContinuousLinearEquiv).surjective v
      change H z (b.repr (e₀ a)) (b.repr (e₀ t)) = H₀ (b.repr (e₀ a)) (b.repr (e₀ t))
      rw [show e₀ a = fiber z a from congrArg (fun M : ASDAdjoint.Fiber E (qMap z) →L[ℝ] ad => M a) he₀,
        show e₀ t = fiber z t from congrArg (fun M : ASDAdjoint.Fiber E (qMap z) →L[ℝ] ad => M t) he₀, hHval z hz]
      have hBr : (fiber z) (originalAdjointCommutator (E.Fiber (qMap z)) a t) =
          originalModelCommutatorBilinear ((fiber z) a) ((fiber z) t) :=
        actualFixedFrameComm E J a₀ _ (hBase z hz) a t
      rw [hBr]
      change b.repr (originalModelCommutatorBilinear (fiber z a) (fiber z t)) =
        b.repr (originalModelCommutatorBilinear (b.repr.symm (b.repr (fiber z a)))
          (b.repr.symm (b.repr (fiber z t))))
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have hWeightAll :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  have hWeight : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hWeightAll.2.1
  have hwPos (z : V) (_hz : z ∈ Uhat) : 0 < w z := (hWeightAll.2.2.1 (qMap z)).1
  have hw : ContDiffOn ℝ ∞ w Uhat := fun z hz =>
    ((hWeight.contMDiffAt.comp z (hqSmooth z hz)).contDiffAt).contDiffWithinAt
  have hBφ (i : Fin 4) : ContDiffOn ℝ ∞ (Bφ i) Uhat :=
    (hB i).add (((hw.inv fun z hz => (hwPos z hz).ne').mul
      (ordinarySmoothDirectional hUhat hw (d i))).smul contDiffOn_const)
  have hΓ (i j p : Fin 4) : ContDiffOn ℝ ∞ (Γ i j p) Uhat := by
    have h₀ : ContDiffOn ℝ ∞ (originalCoverChristoffelLinear gV) Uhat :=
      (original_cover_christoffel_linear_smooth gV).contDiffOn
    have h₁ := h₀.clm_apply (contDiffOn_const (c := d i))
    have h₂ := h₁.clm_apply (contDiffOn_const (c := d j))
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) p).contDiff.comp_contDiffOn h₂
  have hGramSmooth (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => gram z i j) Uhat := by
    as_aux_lemma =>
      refine (original_cover_metric_pairing_smooth gV (d i) (d j)).contDiffOn.congr ?_
      intro z hz
      rw [original_cover_metric_linear_value]
      exact (hGram z hz i j).symm
  have hGinv (i j : Fin 4) := smoothInverseEntry hGramSmooth hGramPos i j
  obtain ⟨Rbig, Rsmall, hRsmall, hR, hBall, hBallSmall, hBallBox⟩ := hBalls
  subst O
  subst Osmall
  obtain ⟨DP, hDP, hPhysical⟩ := OriginalASDTransportedConnectionHasItsFourPhysicalOrdinaryAnchorJetArrays.the_same_transported_native_connection_has_its_four_actual_weighted_physical_chart_slot_jets
    S hGeom reducible hRegular hFrames region readTime hOpenReg hRegion hTime e a₀ Uend hOpenEnd ha₀ hEndSub
      L Uhat _ hUhat hO hCompact hClosure hCoordU hOpenΩ hΩEnd hρ hρpos hMap hReadTime
  obtain ⟨DW, hDW, hWeakProduct⟩ := fixedFrameOrderedHessianDifference
    r Uhat hUhat Rbig Rsmall hRsmall hR hBallBox ginv Bφ Γ hGinv hBφ hΓ H₀ s m hs hm
  refine ⟨max DP DW, hDP.trans_le (le_max_left _ _), ?_⟩
  intro a ha f tail hSource hTarget hF hFi hIsometry hForward push target hPush pulledSlot JetA
    XA hXA A aH DA hA hAvalue X Y hX hY L₀ Nref G₀ dx hRead hCoreOp hWeakDx
  obtain ⟨hcW, _, hWMove, Change, _, supply⟩ :=
    hPhysical a ha f hSource hTarget hF hFi hIsometry hForward hPush
  obtain ⟨read, physical, take, _, _, hPhysicalBound, hPhysicalWeak, _, _, hPhysicalValue⟩ :=
    supply XA hXA
  let ajet := fun i word => physical i word aH
  have hAWeak (i : Fin 4) : ChartWeak r _ s (ajet i) := by
    intro word j hl ψ hψ
    exact (hPhysicalWeak aH).2 i word j hl ψ hψ.1 hψ.2.1 hψ.2.2
  have hAValue (i : Fin 4) : (fun z => ajet i [] z) =ᵐ[phys] pulledSlot A i :=
    hPhysicalValue aH A hAvalue i
  have hMaps : MapsTo f (region e) (region e) := fun q hq =>
    (show f q ∈ tail from hTarget ▸ f.map_source (hSource.symm ▸ hq)).1
  let moved := chart.trans f
  have hqSource (z : V) (hz : z ∈ Uhat) : qMap z ∈ f.source := hSource.symm ▸ hqRegion z hz
  have hMovedSource (z : V) (hz : z ∈ Uhat) : z ∈ moved.source :=
    ⟨(hChart z hz).1, hqSource z hz⟩
  have hfAt (z : V) (hz : z ∈ Uhat) :
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f (qMap z) :=
    (hF _ (hqSource z hz)).contMDiffAt (f.open_source.mem_nhds (hqSource z hz))
  have hMovedAt (z : V) (hz : z ∈ Uhat) :
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ moved z := (hfAt z hz).comp z (hqSmooth z hz)
  have hMovedInv (z : V) (hz : z ∈ Uhat) :
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ moved.symm (moved z) := by
    as_aux_lemma =>
      have hT := f.map_source (hqSource z hz)
      have hFiAt := (hFi _ hT).contMDiffAt (f.open_target.mem_nhds hT)
      change ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chart.symm ∘ f.symm) (f (qMap z))
      apply ContMDiffAt.comp _ _ hFiAt
      rw [f.left_inv (hqSource z hz)]
      exact (hChart z hz).2.2
  have hMovedD (z : V) (hz : z ∈ Uhat) (v : V) :
      mfderiv (𝓡 4) (𝓡 4) moved z v =
        mfderiv (𝓡 4) (𝓡 4) f (qMap z) (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z v) := by
    change mfderiv (𝓡 4) (𝓡 4) (f ∘ qMap) z v = _
    rw [mfderiv_comp z ((hfAt z hz).mdifferentiableAt (by simp))
      ((hqSmooth z hz).mdifferentiableAt (by simp))]
    rfl

  let readMoved (z : V) : ASDAdjoint.Fiber E (moved z) →L[ℝ] F :=
    b.repr.toContinuousLinearMap.comp ((fiber z).comp
      (((originalActualAdjointEndCoefficientLinear E e (qMap z)).inverse).comp
        (originalActualAdjointEndCoefficientLinear E e (moved z))))
  let pull (T : T0) := originalActualAdjointTensorPullback E J e f T
  have movedRead (T : T0) (z : V) : read0 (pull T) z = readMoved z (T (moved z) 0) := by
    have hzero : (fun i : Fin 0 => mfderiv (𝓡 4) (𝓡 4) f (qMap z)
        ((0 : Fin 0 → TangentSpace (𝓡 4) (qMap z)) i)) = 0 := Subsingleton.elim _ _
    simp only [read0, pull, original_actual_adjoint_tensor_pullback_full_value, hzero]
    rfl
  have movedComm (z : V) (hz : z ∈ Uhat) :=
    actualTransportedBracket E J e a₀ (qMap z) (moved z)
      (by obtain ⟨p, hp, ht, hq⟩ := (hRegion e _).mp (hqRegion z hz); exact ⟨p, hp, hq⟩)
      (by obtain ⟨p, hp, ht, hq⟩ := (hRegion e _).mp (hMaps (hqRegion z hz)); exact ⟨p, hp, hq⟩)
      (hBase z hz)
  have parentRef := transportedFirstReferenceInSameFrame S hGeom e (region e) (hOpenReg e)
    (hRegion e) a ha f hSource hMaps hF hFi hForward a₀ qMap Uhat hUhat hqSmooth hqRegion hBase B hBval
  have hRef (T : T0) (hT : CovariantSobolev.SmoothTensor ad T) (z : V) (hz : z ∈ Uhat) :
      ContDiffAt ℝ ∞ (fun y => readMoved y (T (moved y) 0)) z ∧
      ∀ i : Fin 4, readMoved z (Dref.val (fun q => T q 0) (moved z) (mfderiv (𝓡 4) (𝓡 4) moved z (d i))) =
        fderiv ℝ (fun y => readMoved y (T (moved y) 0)) z (d i) +
          B i z (readMoved z (T (moved z) 0)) := by
    as_aux_lemma =>
      have hReadEq : (fun y => readMoved y (T (moved y) 0)) = read0 (pull T) :=
        (funext (movedRead T)).symm
      rw [hReadEq]
      refine ⟨(parentRef T hT z hz).1, ?_⟩
      intro i
      rw [hMovedD z hz, ← movedRead T z]
      exact (parentRef T hT z hz).2 i
  have hMetricMoved (z : V) (hz : z ∈ Uhat) (u v : V) :
      originalCoverMetricLinear gV z u v = g.tensor (moved z)
        (mfderiv (𝓡 4) (𝓡 4) moved z u) (mfderiv (𝓡 4) (𝓡 4) moved z v) := by
    as_aux_lemma =>
      rw [hMovedD z hz, hMovedD z hz]
      change originalCoverMetricLinear gV z u v = g.tensor (f (qMap z))
        (mfderiv (𝓡 4) (𝓡 4) f (qMap z) (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z u))
        (mfderiv (𝓡 4) (𝓡 4) f (qMap z) (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z v))
      rw [← hIsometry _ (hqRegion z hz)]
      have hb (i j : Fin 4) : originalCoverMetricLinear gV z (d i) (d j) = g.tensor (qMap z)
          (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z (d i)) (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z (d j)) := by
        rw [original_cover_metric_linear_value]
        exact hGram z hz i j
      rw [← ordinaryDirectionSum u, ← ordinaryDirectionSum v]
      simp only [map_sum, map_smul, _root_.sum_apply, ContinuousLinearMap.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun v₀ : ℝ => v.ofLp j • (u.ofLp i • v₀)) (hb i j)
  obtain ⟨hAlpha, hCoreFormula⟩ := actualTranslatedSmoothScalarDifference S moved Uhat hUhat
    hMovedSource hMovedAt hMovedInv gV hMetricMoved readMoved H₀ B movedComm hRef
    A DA hA w _ hcW hWeight hw hwPos hWMove
  let α := pulledSlot A
  have aEq {z : V} {hz : z ∈ Uhat} (j : Fin 4) : (fun z => readMoved z (A (moved z)
        (fun _ : Fin 1 => mfderiv (𝓡 4) (𝓡 4) moved z (d j)))) =ᶠ[𝓝 z] α j := by
    filter_upwards [hUhat.mem_nhds hz] with y hy
    change _ = pulledSlot A j y
    simp only [pulledSlot, original_actual_adjoint_tensor_pullback_full_value, hMovedD y hy]
    rfl
  have αAt (z : V) (hz : z ∈ Uhat) (j : Fin 4) :
      ContDiffAt ℝ ∞ (α j) z := by
    have hh := (hAlpha j z hz).contDiffAt (hUhat.mem_nhds hz)
    exact hh.congr_of_eventuallyEq (aEq (z := z) (hz := hz) j).symm
  have αSmooth (j : Fin 4) : ContDiffOn ℝ ∞ (α j) Uhat := fun z hz =>
    (αAt z hz j).contDiffWithinAt
  have hGramEq (z : V) (hz : z ∈ Uhat) : CovariantSobolev.metricGram gV z = gram z := by
    rw [← cover_gram_is_metric_gram]
    ext i j
    exact hGram z hz i j
  let β := fun (j : Fin 4) (z : V) => H₀ (α j z)
  let Q := fun (i j : Fin 4) (z : V) =>
    H₀ (grad (α j) i z) + (Bφ i z).comp (β j z) + (β i z).comp (Bφ j z) +
      (β i z).comp (β j z) - ∑ k : Fin 4, Γ i j k z • β k z
  let Cz := fun z : V => -(∑ i : Fin 4, ∑ j : Fin 4, ginv i j z • Q i j z)
  let Ci := fun (k : Fin 4) (z : V) => -(∑ j : Fin 4, ginv k j z • β j z) -
    ∑ i : Fin 4, ginv i k z • β i z
  have hβ (j : Fin 4) : ContDiffOn ℝ ∞ (β j) Uhat := H₀.contDiff.comp_contDiffOn (αSmooth j)
  have hQ (i j : Fin 4) : ContDiffOn ℝ ∞ (Q i j) Uhat := by
    have hDa := H₀.contDiff.comp_contDiffOn (ordinarySmoothDirectional hUhat (αSmooth j) (d i))
    have hLc := (hBφ i).clm_comp (hβ j)
    have hRc := (hβ i).clm_comp (hBφ j)
    have hQQ := (hβ i).clm_comp (hβ j)
    have hΓsum := ContDiffOn.sum (s := Finset.univ) fun k _ => (hΓ i j k).smul (hβ k)
    exact (((hDa.add hLc).add hRc).add hQQ).sub hΓsum
  have hCz : ContDiffOn ℝ ∞ Cz Uhat := by
    exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hGinv i j).smul (hQ i j)).neg
  have hCi (i : Fin 4) : ContDiffOn ℝ ∞ (Ci i) Uhat := by
    exact (ContDiffOn.sum fun j _ => (hGinv i j).smul (hβ j)).neg.sub
      (ContDiffOn.sum fun j _ => (hGinv j i).smul (hβ j))
  have hGroup (z : V) (θ : F) (dθ : Fin 4 → F) :
      Cz z θ + ∑ k, Ci k z (dθ k) =
        -(∑ i : Fin 4, ∑ j : Fin 4, ginv i j z •
          (H₀ (grad (α j) i z) θ + β j z (dθ i) + Bφ i z (β j z θ) +
            β i z (dθ j + Bφ j z θ) + β i z (β j z θ) - ∑ k : Fin 4, Γ i j k z • β k z θ)) := by
    rw [ordinaryFirstOrderGrouping (fun i j => ginv i j z) (fun i j => Q i j z) (fun j => β j z)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Q, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, _root_.sum_apply, ContinuousLinearMap.smul_apply, map_add]
    congr 1
    abel
  let Zslot (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
  let readZ : X →L[ℝ] Lp F 2 flat :=
    G₀.comp ((PiLp.proj 2 (fun j : Fin 3 => Lp (Zslot j.val) 2 μ) 0).comp X.subtypeL)
  let readD : X →L[ℝ] Lp F 2 flat :=
    (G₀.comp ((PiLp.proj 2 (fun j : Fin 1 => Lp (Zslot j.val) 2 μ) 0).comp Y.subtypeL)).comp (L₀-Nref)
  let core (p : C2) : X := ⟨jet2 p, by
    change jet2 p ∈ (X : Set Jet2)
    rw [hX]
    exact subset_closure (Set.mem_range_self p)⟩
  have coreDense : Dense (Set.range core) := by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    have hx : x.val ∈ Native 0 2 := hX ▸ x.property
    exact hx
  have hOnCore (x : X) (hx : x ∈ Set.range core) :
      (fun p => readD x p) =ᵐ[flat] fun p => Cz p (readZ x p) + ∑ i, Ci i p (dx i x p) := by
    obtain ⟨p, rfl⟩ := hx
    let θ := read0 (pull p.val.val)
    have hθ : ContDiffOn ℝ ∞ θ Uhat := fun z hz => (parentRef _ p.val.property.1 z hz).1.contDiffWithinAt
    have hCoreZero : (fun q => ((core p).val.ofLp 0) q) =ᵐ[μ] val0 p.val.val := by
      apply (p.val.property.2 0).coeFn_toLp.trans
      apply EventuallyEq.of_eq
      funext q
      change CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) p.val.val 0 q = val0 p.val.val q
      have hReadZero := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
        S.reference.val.val Dref p.val.val p.val.property.1 0) q
      refine hReadZero.symm.trans ?_
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      rfl
    have hZ : (fun z => readZ (core p) z) =ᵐ[flat] θ := hRead _ _ hCoreZero
    obtain ⟨qj, hqj, hq0, hqi⟩ :=
      firstReadArray (readZ (core p)) (fun i => dx i (core p)) (hWeakDx (core p))
    have hDq := (OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives.the_same_ordered_weak_jets_agree_with_every_classical_derivative_on_the_open_regular_part
      r _ _ hO hO (Subset.rfl) 1 qj hqj θ (hθ.mono hOU)
      (by rw [hq0]; exact hZ)).1
    have hdq (i : Fin 4) : (fun z => dx i (core p) z) =ᵐ[flat] grad θ i := by
      rw [← hqi i]
      simpa only [List.foldr_cons, List.foldr_nil] using hDq [i] (by simp)
    have hReadCore := hRead _ _ (hCoreOp p (core p) rfl)
    filter_upwards [hReadCore, hZ, ae_all_iff.mpr hdq, ae_restrict_mem hO.measurableSet] with z hAt hz0 hdz hz
    have hzU := hOU hz
    rw [hz0, hGroup]
    simp only [hdz]
    change G₀ (((L₀-Nref) (core p)).val.ofLp 0) z = _
    rw [hAt]
    change read0 (pull _) z = _
    rw [movedRead]
    let αm (j : Fin 4) (y : V) := readMoved y (A (moved y)
      (fun _ : Fin 1 => mfderiv (𝓡 4) (𝓡 4) moved y (d j)))
    let θm (y : V) := readMoved y (p.val.val (moved y) 0)
    let T : T0 := fun q => S.weight q • p.val.val q
    let actual := scalarNativeDeltaCore E J g
      (ASDAdjoint.addToConnection E S.reference.val.val A) DA T
    let ref := scalarNativeDeltaCore E J g S.reference.val.val Dref T
    have hθm : θm = θ := funext fun y => (movedRead p.val.val y).symm
    have hαm (j : Fin 4) : αm j z = α j z := (aEq (z := z) (hz := hzU) j).self_of_nhds
    have hdαm (i j : Fin 4) : grad (αm j) i z = grad (α j) i z := by
      have h : fderiv ℝ (αm j) z = fderiv ℝ (α j) z :=
        (aEq (z := z) (hz := hzU) j).fderiv_eq
      exact congrArg (fun D : V →L[ℝ] F => D (d i)) h
    have hFormula :
        readMoved z ((S.weight (moved z))⁻¹ • (actual (moved z) 0 - ref (moved z) 0)) =
          -(∑ i : Fin 4, ∑ j : Fin 4,
            (CovariantSobolev.metricGram gV z)⁻¹ i j •
              (H₀ (grad (αm j) i z) (θm z) +
                H₀ (αm j z) (grad θm i z) +
                Bφ i z (H₀ (αm j z) (θm z)) +
                H₀ (αm i z) (grad θm j z + Bφ j z (θm z)) +
                H₀ (αm i z) (H₀ (αm j z) (θm z)) -
                ∑ k : Fin 4, Γ i j k z • H₀ (αm k z) (θm z))) :=
      hCoreFormula p.val.val p.val.property.1 z hzU
    rw [hθm, hGramEq z hzU] at hFormula
    simp only [hdαm, hαm] at hFormula
    change readMoved z ((S.weight (moved z))⁻¹ • (actual (moved z) 0 - ref (moved z) 0)) = _
    exact hFormula
  have hSameClosed := closedReadOnSameDenseCore hO hCompact hClosure (Set.range core) coreDense
    readZ readD dx Cz Ci hCz hCi hOnCore
  have hFlat (i : Fin 4) : (fun z => ajet i [] z) =ᵐ[flat] α i := by
    as_aux_lemma =>
      have hρM := (hρ.continuousOn.mono hOU).aemeasurable hO.measurableSet (μ := vol)
      have hA := (ae_withDensity_iff' hρM.ennreal_ofReal).mp (hAValue i)
      exact (hA.and (ae_restrict_mem hO.measurableSet)).mono fun z hz =>
        hz.1 (ENNReal.ofReal_pos.mpr (hρpos z (hOU hz.2))).ne'
  have hAj (i j : Fin 4) : (fun z => ajet j [i] z) =ᵐ[flat] grad (α j) i := by
    have hS := (OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives.the_same_ordered_weak_jets_agree_with_every_classical_derivative_on_the_open_regular_part
      r _ _ hO hO (Subset.rfl) s (ajet j) (hAWeak j) (α j) ((αSmooth j).mono hOU) (hFlat j)).1
    simpa only [List.foldr_cons, List.foldr_nil] using hS [i] (by simp; omega)
  refine ⟨ajet, (fun i w j l ψ hψ hψc hs => hAWeak i w j l ψ ⟨hψ,hψc,hs⟩), hAValue, ?_, ?_⟩
  · intro i word hw
    exact ((le_add_of_nonneg_left (sq_nonneg ‖read word aH‖)).trans
      (hPhysicalBound i word hw aH)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _))
  intro x u hu hu0 c0 c1 diff
  have huWeak : ChartWeak r _ (m+1) u := fun word i hw v hv => hu word i hw v hv.1 hv.2.1 hv.2.2
  have huD := firstSlotOfSameWeakValue _ hO u (readZ x) (fun i => dx i x)
    (fun w i hw ψ hψ => huWeak w i (by omega) ψ hψ) (hWeakDx x) (Lp.ext hu0)
  obtain ⟨out, hWeak, hOut, hOutBound⟩ := hWeakProduct ajet u hAWeak huWeak
  have hMeasure : small ≤ flat := Measure.restrict_mono hSmallO le_rfl
  have hSameDiff : (fun z => out [] z) =ᵐ[small] diff := by
    as_aux_lemma =>
      filter_upwards [hOut, ae_restrict_mem hSmall.measurableSet] with z hz hzSmall
      have hzU := hOU (hSmallO hzSmall)
      change out [] z = _ at hz
      change out [] z = diff z
      dsimp only [diff, c0, c1]
      rw [hHEq z hzU, fixedFrameDerivative Uhat hUhat H H₀ hHEq z hzU]
      simpa only [ContinuousLinearMap.zero_apply, zero_add] using hz
  have hOutNative : (fun z => out [] z) =ᵐ[small] fun z => readD x z := by
    as_aux_lemma =>
      filter_upwards [hOut, hMeasure.absolutelyContinuous.ae_le (hSameClosed x),
        hMeasure.absolutelyContinuous.ae_le (ae_all_iff.mpr hFlat),
        hMeasure.absolutelyContinuous.ae_le (ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAj i))),
        hMeasure.absolutelyContinuous.ae_le hu0] with z hOutz hReadz h0 h1 hu0z
      have hUvalue : u [] z = readZ x z := hu0z
      rw [hReadz, hGroup, hOutz]
      simp only [β, h0, h1, hUvalue, huD]
      rfl
  refine ⟨out, (fun word i hw v hv hvc hvs => hWeak word i hw v ⟨hv,hvc,hvs⟩),
    hSameDiff, hOutNative, ?_⟩
  intro word hw
  apply (hOutBound word hw).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

run_cmd recordBoundary "SAME_CLOSED_NATIVE_HESSIAN_DIFFERENCE_AND_HIGH_WEAK_ARRAY"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder





