import KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAndConnectionPlateauSupplyTheHighScalarInverse

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMixedEndReturnsCompleteItsActualHighInverse
universe u

private def actualHighInverseType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat → ∀ (hOrder : 4 ≤ S.order),
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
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
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
    ∀ (A : S.Solution) (aRef aNorm : Tensor 1) (aH : W 1 S.order),
      CovariantSobolev.SmoothTensor ad aNorm →
      Phys 1 S.order (fun _ => 1) aH aNorm →
      aRef = (fun q : P => S.weight q • aNorm q) →
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    let Jet0 := ASDDomains.JetSpace S.measure 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 0;
    let Jet2 := ASDDomains.JetSpace S.measure 0 2;
    let Native2 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 2;
    ∀ (Xs : (j : ℕ) → Submodule ℝ (ASDDomains.JetSpace S.measure 0 j)) [CompleteSpace (Xs 2)],
      let X := Xs 2;
      let Y := Xs 0;
      ∀ (hXs : ∀ j, (Xs j : Set (ASDDomains.JetSpace S.measure 0 j)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 j),
    ∀ (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ y : Y, (encY y).val = y.val) →
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q (fun _ => v) = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      (∀ q ∈ region false,
        OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q
          (ζ q 0) = AdjointModelIdentification.modelIdentification.val.symm FixedCone.referenceColor) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let V := lp (fun _ : ℕ => ℂ) 2;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        let color := FixedCone.referenceColor;
        ∀ hc : MemLp (fun _ : B false => color) 2 (μb false),
          let fR := hc.toLp (fun _ : B false => color);
          0 < ‖fR‖⁻¹ →
          readScalar false (b 0) = WithLp.toLp 2 (‖fR‖⁻¹ • fR,0) →
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q =>
            if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
        let cR : Tensor 0 := fun q => step false 2 q • ζ q;
        ∀ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (Rlow : D ≃L[ℝ] Y),
          CovariantSobolev.SmoothTensor ad aRef →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) →
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) →
          (∀ x : D, Rlow x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) →
          (∀ x : X, (encX x).val = x.val) →
          let k := S.order + 1;
          let h := S.order - 1;
          let Jet := fun j : ℕ => ASDDomains.JetSpace μ 0 j;
          let Native := fun j : ℕ => ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 j;
          let M := Completion.Ambient disk;
          let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
          (∀ e q, r e q = actualCompletedHeight disk q.val) →
          (∀ e, Continuous (r e)) →
          (∀ e, ∃ z : cyl, off e z) →
          ∀ (q₀ : P) (XA : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order)),
            (XA : Set (ASDDomains.JetSpace μ 1 S.order)) =
              ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 1 S.order →
          ∀ (loX : Xs k →L[ℝ] X) (loY : Xs h →L[ℝ] Y),
            (∀ (x : Xs k) (i : Fin 3), (loX x).val.ofLp i =
                x.val.ofLp (Fin.castLE (Nat.succ_le_succ (Nat.succ_le_succ (le_trans (by decide : 1 ≤ 4) hOrder))) i)) →
            (∀ y : Xs h, (loY y).val.ofLp 0 = y.val.ofLp 0) →
          let Core := fun p j : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref p j;
          let jet := fun (p j : ℕ) (a : Core p j) =>
            ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref p j a;
          let phys := fun (p j : ℕ) (a : W p j) (u : Tensor p) => Phys p j S.weight a u;
          let scalar := fun (u : Tensor 0) (q : P) => S.weight q • u q;
          let invScale := fun (u : Tensor 0) (q : P) => (S.weight q)⁻¹ • u q;
          let coeff := fun (u : Tensor 0) (j : ℕ) =>
            CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) u j;
          let s := S.order;
          (∀ (u : Core 0 2) (x : X), x.val = jet 0 2 u →
            ∃ v : Core 0 0, v.val.val = invScale (Δref (scalar u.val.val)) ∧
              (Nref x).val = jet 0 0 v) →
                  let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
                  let Bm := fun e m => em e '' {z : cyl | z.2.val ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                  let strip := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                  let small := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
                  let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
                  let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
                  let b := fun (m : ℕ) (t : ℝ) => Real.smoothTransition (2 * ((t-m)-3/2)) -
                    Real.smoothTransition (2 * ((t-(m+1 : ℕ))-3/2));
                  let cut := fun t : ℝ => Real.sin ((Real.pi/2) * Real.smoothTransition (t-2));
                  let base := fun (j : Fin 3) (t : ℝ) => (cut (t+j.val))^2 * b 0 t;
                  let SmoothLift := fun (χ : M → ℝ) =>
                    ∀ s : Completion.Surface disk,
                      let C := S.atlas.charts s;
                      let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
                      let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
                      ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
                        ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
                  let CutoffData := fun (γ₀ : Bool → Fin 3 → M → ℝ) =>
                    ∀ e j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ₀ e j) ∧ HasCompactSupport (γ₀ e j) ∧
                      tsupport (γ₀ e j) ⊆ Am e 0 ∧ SmoothLift (γ₀ e j) ∧
                      (∀ q : M, 0 ≤ γ₀ e j q ∧ γ₀ e j q ≤ 1) ∧
                      ∀ z : cyl, γ₀ e j (em e z) = base j z.2.val;
                  let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
                    ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                      (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                      (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                        g.tensor q v w = g.tensor (f e m q)
                          (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                      (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                        let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                        f e m (ASDGeometry.endPoint S.completion e z hz) =
                          ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                            (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
                      let push : P → P := by classical exact (region e).piecewise (f e m) id;
                      MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
                  let V := Model 4;
                  ∀ (Ω : Bool → Set M) (L : Bool → P → V ≃L[ℝ] V)
                    (rOrd : Bool → P → ℝ) (rAxis : Bool → Completion.Surface disk → ℝ),
                    (∀ e, IsOpen (Ω e) ∧ Am e 0 ⊆ Ω e) →
                    (∀ e a, a.val ∈ Ω e → 0 < rOrd e a) →
                    (∀ e a, Completion.surfaceMap disk a ∈ Ω e → 0 < rAxis e a) →
                  let RegularWindow := fun (e : Bool) (W : Set M) =>
                    ∃ (a : P) (r : ℝ), a.val ∈ Ω e ∧ 0 < r ∧ r < rOrd e a ∧
                      let c := extChartAt (𝓡 4) a;
                      let coord := fun z : V => c a + L e a z;
                      let qMap := fun z : V => c.symm (coord z);
                      let shell := Metric.closedBall (0 : V) r;
                      let ball := Metric.ball (0 : V) r;
                      shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
                      W = (Subtype.val : P → M) '' (qMap '' ball) ∧
                      IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
                      (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω e ∧
                      ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
                        let β := fun q : P => f q.val;
                        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball;
                  let AxisWindow := fun (e : Bool) (W : Set M) =>
                    ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω e ∧
                      0 < r ∧ r < rAxis e s ∧
                      let C := S.atlas.charts s;
                      let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
                      let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
                      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
                      let shell := Metric.closedBall x₀ r;
                      let ball := Metric.ball x₀ r;
                      x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
                      (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
                      shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω e ∧
                      (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
                      (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
                      ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
                        SmoothLift f →
                        ∃ χ : V → ℝ,
                          ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
                          (∀ z ∈ U, χ z = f (Φ z)) ∧
                          (∀ z ∉ U, χ z = 0) ∧
                          (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z);
                  let LocalReturn := fun (e : Bool) (W : Set M) =>
                    ∀ β : Fin 3 → M → ℝ,
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                        tsupport (β j) ⊆ W ∧ tsupport (β j) ⊆ Am e 0 ∧ SmoothLift (β j) ∧
                        (∀ q : M, 0 ≤ β j q ∧ β j q ≤ 1)) →
                      ∃ D > (0 : ℝ),
                        ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f →
                          ∀ (m : ℕ) (γ : P → ℝ),
                            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ strip e m →
                            (∀ q ∈ region e, γ (f e m q) = β (mode m) q.val) →
                            ∀ (x : X) (yCorrected : Xs h), (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 →
                              ∃ patch : Xs k,
                                ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                                (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                                  q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                                ‖patch‖^2 ≤ D *
                                  ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                                   (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ));
                  (∀ e W, IsOpen W → closure W ⊆ Ω e → RegularWindow e W → LocalReturn e W) →
                  (∀ e W, IsOpen W → closure W ⊆ Ω e → AxisWindow e W → LocalReturn e W) →
                        ∃ (Ghigh : WithLp 2 (Xs k × ℝ) →L[ℝ] Xs h)
                          (Rhigh : WithLp 2 (Xs k × ℝ) ≃L[ℝ] Xs h) (C : ℝ),
                          Rhigh.toContinuousLinearMap = Ghigh ∧ 0 < C ∧
                          (∀ d, loY (Ghigh d) =
                            Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2))) ∧
                          (∀ (u : Core 0 k) (x : Xs k), x.val = jet 0 k u →
                            ∀ c : ℝ,
                              (fun q : P => (Ghigh (WithLp.toLp 2 (x,c))).val.ofLp 0 q) =ᵐ[μ]
                                coeff (invScale (ΔA (scalar u.val.val) + ΔA (c • cR))) 0) ∧
                          ∀ y : Xs h,
                            let low := WithLp.ofLp (Rlow.symm (loY y));
                            let high := WithLp.ofLp (Rhigh.symm y);
                            loX high.1 = low.1 ∧ high.2 = low.2 ∧
                            ‖Rhigh.symm y‖ ≤ C * ‖y‖ ∧
                            high.1.val.ofLp 0 = low.1.val.ofLp 0 ∧
                            ∀ T : Tensor 0,
                              phys 0 2 ⟨low.1.val,by
                                exact (Set.ext_iff.mp (hXs 2) low.1.val).1 low.1.property⟩ T →
                              phys 0 k ⟨high.1.val,by
                                exact (Set.ext_iff.mp (hXs k) high.1.val).1 high.1.property⟩ T

private theorem pad_finite_end_windows {M : Type*} [TopologicalSpace M]
    (A Ω : Bool → Set M) (Window : Bool → Set M → Prop)
    (hCover : ∀ e, ∃ (n : ℕ) (W : Fin n → Set M),
      (∀ i, IsOpen (W i) ∧ closure (W i) ⊆ Ω e ∧ Window e (W i)) ∧ A e ⊆ ⋃ i, W i) :
    ∃ (N : ℕ) (W : Bool → Fin N → Set M),
      (∀ e i, IsOpen (W e i) ∧ closure (W e i) ⊆ Ω e ∧
        (W e i = ∅ ∨ Window e (W e i))) ∧
      (∀ e, A e ⊆ ⋃ i, W e i) := by
  classical
  choose n windows hWindows hInside using hCover
  let N := max (n false) (n true)
  have hSize (e : Bool) : n e ≤ N := by
    cases e
    · exact le_max_left _ _
    · exact le_max_right _ _
  let W : Bool → Fin N → Set M := fun e i =>
    if hi : i.val < n e then windows e ⟨i.val, hi⟩ else ∅
  refine ⟨N, W, ?_, ?_⟩
  · intro e i
    by_cases hi : i.val < n e
    · have hWi : W e i = windows e ⟨i.val, hi⟩ := dite_eq_left hi
      rw [hWi]
      have hWindow := hWindows e ⟨i.val, hi⟩
      exact ⟨hWindow.1, hWindow.2.1, Or.inr hWindow.2.2⟩
    · have hWi : W e i = ∅ := dite_eq_right hi
      rw [hWi, closure_empty]
      exact ⟨isOpen_empty, empty_subset _, Or.inl rfl⟩
  · intro e x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hInside e hx)
    let ip := Fin.castLE (hSize e) i
    have hValid : ip.val < n e := i.isLt
    have hiEq : (⟨ip.val, hValid⟩ : Fin (n e)) = i := Fin.ext rfl
    have hWi : W e ip = windows e i := (dite_eq_left hValid).trans (congrArg (windows e) hiEq)
    exact Set.mem_iUnion.mpr ⟨ip, hWi.symm ▸ hi⟩

private theorem scalar_eq_zero_of_empty_tsupport {P : Type*} [TopologicalSpace P]
    {f : P → ℝ} (hSupport : tsupport f ⊆ ∅) : f = 0 := by
  funext q
  change f q = 0
  by_contra hq
  have hEmpty := hSupport (subset_closure (show q ∈ Function.support f from hq))
  exact hEmpty

private theorem translated_scalar_eq_zero {P : Type*} [TopologicalSpace P]
    (f : OpenPartialHomeomorph P P) (region tail strip : Set P)
    (hSource : f.source = region) (hTarget : f.target = tail) (hStrip : strip ⊆ tail)
    {γ : P → ℝ} (hSupport : tsupport γ ⊆ strip)
    (hTranslate : ∀ q ∈ region, γ (f q) = 0) : γ = 0 := by
  funext q
  change γ q = 0
  by_cases hq : q ∈ f.target
  · have hqSource : f.symm q ∈ region := hSource ▸ f.map_target hq
    have hZero := hTranslate (f.symm q) hqSource
    rwa [f.right_inv hq] at hZero
  · by_contra hNonzero
    have hSupportQ := hSupport (subset_closure (show q ∈ Function.support γ from hNonzero))
    exact hq (hTarget.symm ▸ hStrip hSupportQ)

private theorem zero_native_slot_ae {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} {μ : ASDGeometry.VolumeMeasure G} {j : ℕ}
    (X : Submodule ℝ (ASDDomains.JetSpace μ 0 j)) (i : Fin (j + 1)) :
    (fun q : ASDGeometry.Complement G => (0 : X).val.ofLp i q) =ᵐ[μ] 0 := by
  have hZero : (0 : X).val.ofLp i = 0 := by simp
  rw [hZero]
  exact Lp.coeFn_zero _ _ _

private theorem zero_native_patch {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} {μ : ASDGeometry.VolumeMeasure G}
    {k : ℕ} (X : Submodule ℝ (ASDDomains.JetSpace μ 0 k))
    (strip : Set (ASDGeometry.Complement G)) (γ : ASDGeometry.Complement G → ℝ)
    (hγ : γ = 0) (x : ASDDomains.JetSpace μ 0 2) {energy : ℝ} (hEnergy : 0 ≤ energy) :
    ∃ patch : X,
      ((fun q : ASDGeometry.Complement G => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.ofLp 0 q) ∧
      (∀ j : Fin (k + 1), ∀ᵐ q ∂μ, q ∉ strip → patch.val.ofLp j q = 0) ∧
      ‖patch‖ ^ 2 ≤ 1 * energy := by
  refine ⟨0, ?_, ?_, ?_⟩
  · filter_upwards [zero_native_slot_ae X 0] with q hq
    simpa only [hγ, Pi.zero_apply, zero_smul] using hq
  · intro j
    filter_upwards [zero_native_slot_ae X j] with q hq
    exact fun _ => hq
  · simpa using hEnergy

private theorem finite_positive_bound {I : Type*} [Fintype I]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ D > (0 : ℝ), ∀ i, d i ≤ D := by
  classical
  let total := ∑ i, d i
  have hTotal : 0 ≤ total := Finset.sum_nonneg fun i _ => (hd i).le
  refine ⟨1 + total, by linarith only [hTotal], ?_⟩
  intro i
  have hi : d i ≤ total :=
    Finset.single_le_sum (fun j _ => (hd j).le) (Finset.mem_univ i)
  linarith only [hi]

theorem the_same_mixed_end_patches_complete_the_original_high_scalar_inverse :
    actualHighInverseType := by
  classical
  intro K disk ν omega S hGeom hFlat hOrder hRegular P
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys cyl off g ad region time hOpen hDisj hRegion hTime hTimeMeas
    hw hwPos aSol aRef aNorm aH haNorm hNormReal haRefEq
    hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    Jet0 Native0 Jet2 Native2 Xs _ X Y hXs encX encY readX readY
    hEncY hPhysX hPhysY hLinearX hLinearY Δref ΔA Core2 liftCore physicalCore
    hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ coefficientBasis D hζValue
    hν z₀ Kb B μb EndR EndH H spectral b freq readScalar ι TB
    hRot hι hNativeGraph hDiag gap hGapPos hδ hGap hFreqZero hFreqGap color hc fR hfInv hb
    step cR L₀ gR gRef Rlow hRefSmooth hReferenceColumn hL₀ hGR hRlow hEncX
    k h Jet Native M em hHeight hReadCont hNonempty q₀ XA hXA loX loY hLoX hLoY
    Core jet phys scalar invScale coeff s hNrefCore
    Am Bm strip small tail mode bump cut base SmoothLift CutoffData ShiftData V
    Ω L rOrd rAxis hΩ hOrdRadius hAxisRadius RegularWindow AxisWindow LocalReturn
    hRegularReturn hAxisReturn
  have hSlabs :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  have hBaseCover (e : Bool) :
      ∃ (n : ℕ) (W : Fin n → Set M),
        (∀ i, IsOpen (W i) ∧ closure (W i) ⊆ Ω e ∧
          (RegularWindow e (W i) ∨ AxisWindow e (W i))) ∧ Am e 0 ⊆ ⋃ i, W i := by
    have hCompact : IsCompact (Am e 0) := by
      simpa only [Am, em, Nat.cast_zero, add_zero] using (hSlabs.1 e 0).1
    obtain ⟨n, W, hW, hCover, _⟩ :=
      OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles
        S (Nat.cast_pos.mp hν) hGeom (Am e 0) (Ω e) hCompact
        (hΩ e).1 (hΩ e).2 (L e) (rOrd e) (rAxis e) (hOrdRadius e) (hAxisRadius e)
    exact ⟨n, W, hW, hCover⟩
  obtain ⟨N, Wpatch, hWindows, hCover⟩ :=
    pad_finite_end_windows (fun e => Am e 0) Ω
      (fun e W => RegularWindow e W ∨ AxisWindow e W) hBaseCover

  have hStripTail (e : Bool) (m : ℕ) : strip e m ⊆ tail e m := by
    rintro q ⟨hq, hlo, _⟩
    exact ⟨hq, by linarith only [hlo]⟩
  have hEnergyNonnegative (x : X) (yCorrected : Xs h) (e : Bool) (m : ℕ) :
      0 ≤ (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖ ^ 2 ∂μ) +
        (∑ j : Fin (h + 1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖ ^ 2 ∂μ) :=
    add_nonneg
      (Finset.sum_nonneg fun j _ => integral_nonneg fun q => sq_nonneg ‖x.val.ofLp j q‖)
      (Finset.sum_nonneg fun j _ => integral_nonneg fun q => sq_nonneg ‖yCorrected.val.ofLp j q‖)

  refine
    OriginalASDActualBodyAndConnectionPlateauSupplyTheHighScalarInverse.the_same_actual_body_and_connection_plateaus_supply_the_higher_scalar_inverse
      S hGeom hFlat hOrder hRegular hFrames region time hOpen hDisj hRegion hTime hTimeMeas
      hw hwPos aSol aRef aNorm aH haNorm hNormReal haRefEq hAReal hAWeighted
      Aactual hAc DA model Xs hXs encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
      hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit hζValue
      hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
      gap hGapPos hδ hGap hFreqZero hFreqGap hc hfInv hb
      L₀ gR gRef Rlow hRefSmooth hReferenceColumn hL₀ hGR hRlow hEncX
      hHeight hReadCont hNonempty q₀ XA hXA loX loY hLoX hLoY hNrefCore
      N Wpatch (fun e i => (hWindows e i).1) hCover ?_

  intro f γ₀ hf hγ₀ ρ hρ _hPartition γbase γ hγ
  have hBase (e : Bool) (i : Fin N) (j : Fin 3) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γbase e j i) ∧
      HasCompactSupport (γbase e j i) ∧ tsupport (γbase e j i) ⊆ Wpatch e i ∧
      tsupport (γbase e j i) ⊆ Am e 0 ∧ SmoothLift (γbase e j i) ∧
      (∀ q : M, 0 ≤ γbase e j i q ∧ γbase e j i q ≤ 1) := by
    have hBaseCut := hγ₀ e j
    have hPartitionCut := hρ e i
    refine ⟨hBaseCut.1.mul hPartitionCut.1, hBaseCut.2.1.mul_right,
      tsupport_mul_subset_right.trans hPartitionCut.2.2.1,
      tsupport_mul_subset_left.trans hBaseCut.2.2.1, ?_, ?_⟩
    · intro t
      have hLeft := hBaseCut.2.2.2.1 t
      have hRight := hPartitionCut.2.2.2.2 t
      refine ⟨hLeft.1.mul hRight.1, ?_⟩
      intro a z hz
      exact congrArg₂ (fun x y : ℝ => x * y) (hLeft.2 a hz) (hRight.2 a hz)
    · intro q
      have hLeft := hBaseCut.2.2.2.2.1 q
      have hRight := hPartitionCut.2.2.2.1 q
      exact ⟨mul_nonneg hLeft.1 hRight.1,
        (mul_le_mul_of_nonneg_right hLeft.2 hRight.1).trans (by simpa using hRight.2)⟩

  let PatchReturn (e : Bool) (i : Fin N) (d : ℝ) (m : ℕ) (x : X) (yCorrected : Xs h) :=
    ∃ patch : Xs k,
      ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ e m i q • x.val.ofLp 0 q) ∧
      (∀ j : Fin (k + 1), ∀ᵐ q ∂μ, q ∉ strip e m → patch.val.ofLp j q = 0) ∧
      ‖patch‖ ^ 2 ≤ d *
        ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖ ^ 2 ∂μ) +
          (∑ j : Fin (h + 1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖ ^ 2 ∂μ))
  have hWindowBounds (e : Bool) (i : Fin N) :
      ∃ d > (0 : ℝ), ∀ (m : ℕ) (x : X) (yCorrected : Xs h),
        (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 → PatchReturn e i d m x yCorrected := by
    have hWindow := hWindows e i
    rcases hWindow.2.2 with hEmpty | hOccupied
    · refine ⟨1, zero_lt_one, ?_⟩
      intro m x yCorrected hMatch
      have hBaseSupport : tsupport (γbase e (mode m) i) ⊆ ∅ := by
        simpa only [hEmpty] using (hBase e i (mode m)).2.2.1
      have hBaseZero := scalar_eq_zero_of_empty_tsupport hBaseSupport
      have hMovedZero : γ e m i = 0 :=
        translated_scalar_eq_zero (f e m) (region e) (tail e m) (strip e m)
          (hf e m).1 (hf e m).2.1 (hStripTail e m) (hγ e m i).2.1
          (fun q hq => ((hγ e m i).2.2 q hq).trans (congrFun hBaseZero q.val))
      exact zero_native_patch (Xs k) (strip e m) (γ e m i) hMovedZero x.val
        (hEnergyNonnegative x yCorrected e m)
    · have hReturn : LocalReturn e (Wpatch e i) :=
        hOccupied.elim
          (hRegularReturn e (Wpatch e i) hWindow.1 hWindow.2.1)
          (hAxisReturn e (Wpatch e i) hWindow.1 hWindow.2.1)
      obtain ⟨d, hd, hUse⟩ := hReturn (fun j => γbase e j i) (hBase e i)
      refine ⟨d, hd, ?_⟩
      intro m x yCorrected hMatch
      exact hUse f hf m (γ e m i) (hγ e m i).1 (hγ e m i).2.1
        (hγ e m i).2.2 x yCorrected hMatch
  choose d hd hReturn using hWindowBounds
  obtain ⟨Dpatch, hDpatch, hUniform⟩ :=
    finite_positive_bound (fun ei : Bool × Fin N => d ei.1 ei.2) (fun ei => hd ei.1 ei.2)
  refine ⟨Dpatch, hDpatch, ?_⟩
  intro x yCorrected hMatch e m i
  obtain ⟨patch, hValue, hSupport, hEstimate⟩ :=
    hReturn e i m x yCorrected hMatch
  exact ⟨patch, hValue, hSupport,
    hEstimate.trans (mul_le_mul_of_nonneg_right (hUniform (e, i))
      (hEnergyNonnegative x yCorrected e m))⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMixedEndReturnsCompleteItsActualHighInverse
