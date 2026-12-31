import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedInverseSuppliesItsSameRegularChartSolutionAndSource
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped MatrixOrder
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedInverseGainsTwoOrdersInItsSameRegularChart

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1421:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_617e0eadfd9b_B1421_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open scoped InnerProductSpace

set_option linter.style.haveILetI false in
private theorem delta_of_transported_adjoint_connection
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A₁ A₂ : E.NativeConnection) (h : A₁ = A₂)
        (D : ASDAdjoint.NativeAdjointConnection E J A₂),
      scalarNativeDeltaCore E J g A₁ (h.symm ▸ D) = scalarNativeDeltaCore E J g A₂ D := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A₁ A₂ h D
  cases h
  rfl

private theorem restricted_pairing_eq_of_first_ae {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure P} (U : Set P) {f f' : P → F} (g : P → F)
    (h : f =ᵐ[μ] f') :
    (∫ p : P, inner ℝ (f p) (g p) ∂(μ.restrict U)) =
      ∫ p : P, inner ℝ (f' p) (g p) ∂(μ.restrict U) := by
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self)] with p hp
  exact congrArg (fun v => inner ℝ v (g p)) hp

run_cmd recordBoundary "ACTUAL_CONNECTION_TRANSPORT_AND_RESTRICTED_PAIRING"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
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
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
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
    ∀ (X : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (Y : Submodule ℝ Jet0),
      (Y : Set Jet0) = Native0 →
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
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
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
        ∃ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (L LrefExt : D →L[ℝ] Y),
          CovariantSobolev.SmoothTensor ad cR ∧
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) ∧
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) ∧
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) ∧
          (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
          (∀ x : D, LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
          IsCompactOperator (L - LrefExt : D →L[ℝ] Y) ∧
          L.IsFredholm ∧ LrefExt.IsFredholm ∧ LrefExt.rangeᗮ = ⊥ ∧
          L.range = ⊤ ∧ LrefExt.range = ⊤ ∧ L.index = 0 ∧ LrefExt.index = 0 ∧
          ∃ (R : D ≃L[ℝ] L.range) (Rfull : D ≃L[ℝ] Y),
            (∀ x : D, (R x : Y) = L x) ∧ (∀ x : D, Rfull x = L x) ∧
            (∀ y : L.range, Rfull.symm y.val = R.symm y) ∧
            L.comp Rfull.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y ∧
            Rfull.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ D ∧
            ∃ C > (0 : ℝ),
              (∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖) ∧
              (∀ y : Y, ‖Rfull.symm y‖ ≤ C * ‖y‖) ∧
              let Z := CovariantSobolev.JetValue (n := 4)
                (r := ASDDomains.coefficientDimension) 0 0;
              let val := fun (T : Tensor 0) (q : P) =>
                (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
                  ad g q ASDDomains.coefficientBasis (T q) : Z);
              let testAdj := fun (v : Tensor 0) (q : P) =>
                S.weight q • ΔA (fun p => (S.weight p)⁻¹ • v p) q;
              let Test := fun (U : Set P) (v : Tensor 0) =>
                CovariantSobolev.SmoothTensor ad v ∧
                ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0;
              (∀ (U : Set P), IsOpen U → ∀ (v : Tensor 0), Test U v →
                MemLp (val v) 2 μ ∧ MemLp (val (testAdj v)) 2 μ ∧ Test U (testAdj v) ∧
                ∀ y : Y,
                  let d := Rfull.symm y;
                  let x := (WithLp.ofLp d).1;
                  let c := (WithLp.ofLp d).2;
                  (∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdj v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U)) ∧
              (∀ a : P,
    let V := Model 4;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let r := Fintype.card I0;
    let A := EuclideanSpace ℝ (Fin r);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a;
    let read0 := AdjointTensorChartReadout.localReadout S.bundle S.adjoint (p := 0) g a (stdOrthonormalBasis ℝ ad);
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (Uhat : Set V),
      let coord := fun x : V => c a + L x;
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      let ρ := fun x : V => jac * AdjointCoordinateDensity.density S.completion g a (coord x);
      let phat := fun x : V => S.weight (c.symm (coord x));
      let phys := ((volume : Measure V).restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x));
      IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
      closure Uhat ⊆ (coord ⁻¹' U) ∩ box ∧
      ContDiffOn ℝ ∞ ρ Uhat ∧ (∀ x ∈ Uhat, 0 < ρ x) ∧
      ContDiffOn ℝ ∞ phat Uhat ∧ (∀ x ∈ Uhat, 0 < phat x) ∧
      Measure.map (fun x : V => c.symm (coord x)) phys =
        μ.restrict (c.source ∩ c ⁻¹' (coord '' Uhat)) ∧
      ∃ (gram : V → Mat) (lower : Fin 4 → V → A →L[ℝ] A) (zero : V → A →L[ℝ] A),
        ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, (gram x).PosDef) ∧ gram 0 = 1 ∧
        (∀ i, ContDiffOn ℝ ∞ (lower i) Uhat) ∧ ContDiffOn ℝ ∞ zero Uhat ∧
        let Pcover := fun (f : V → A) (x : V) =>
          -(∑ i : Fin 4, ∑ j : Fin 4,
            ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
              fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
          (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
        (∀ T : Tensor 0, CovariantSobolev.SmoothTensor ad T → ∀ x ∈ Uhat,
          Pcover (fun y => R (read0 T (coord y))) x =
            phat x • R (read0 (ΔA (fun q => (S.weight q)⁻¹ • T q)) (coord x))) ∧
        let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
        IsOpen Ω ∧
        ∃ radius : ℝ, 0 < radius ∧ Metric.closedBall (0 : V) radius ⊆ Uhat ∧
          ∀ rout : ℝ, 0 < rout → rout < radius →
          let outer := Metric.ball (0 : V) rout;
          let innerBall := Metric.ball (0 : V) (rout / 2);
          let outerFlat := (volume : Measure V).restrict outer;
          let innerFlat := (volume : Measure V).restrict innerBall;
          let outerPhys := outerFlat.withDensity (fun x => ENNReal.ofReal (ρ x));
          let deriv := fun (f : V → A) (i : Fin 4) x => fderiv ℝ f x (d i);
          let LocalTest := fun (O : Set V) (v : V → A) =>
            ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
          ∀ k : ℕ, ∃ Creg > (0 : ℝ),
        ∀ y : Y,
          let inv := Rfull.symm y;
          let x := (WithLp.ofLp inv).1;
          let cartan := (WithLp.ofLp inv).2;
          let u := fun q : P => (S.weight q)⁻¹ • readX x q;
          let f := fun q : P => (S.weight q)⁻¹ • readY (y - gR cartan) q;
          ((fun q : P => val u q) =ᵐ[μ] fun q => (encX x).val.ofLp 0 q) ∧
          ((fun q : P => val f q) =ᵐ[μ] fun q => (y - gR cartan).val.ofLp 0 q) ∧
          ∃ (uG fG : Lp A 2 phys),
            (fun x : V => uG x) =ᵐ[phys] (fun x => R (read0 u (coord x))) ∧
            (fun x : V => fG x) =ᵐ[phys] (fun x => R (read0 f (coord x))) ∧
            eLpNorm (fun x : V => uG x) 2 phys = eLpNorm (val u) 2 (μ.restrict Ω) ∧
            eLpNorm (fun x : V => fG x) 2 phys = eLpNorm (val f) 2 (μ.restrict Ω) ∧
            (∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
              Integrable (fun x : V => inner ℝ (uG x) (Pcover v x)) phys ∧
              Integrable (fun x : V => inner ℝ (fG x) (v x)) phys ∧
              (∫ x : V, inner ℝ (uG x) (Pcover v x) ∂phys) =
                ∫ x : V, inner ℝ (fG x) (v x) ∂phys) ∧
            ∃ uB fB : Lp A 2 outerPhys,
              (fun x : V => uB x) =ᵐ[outerPhys] (fun x => uG x) ∧
              (fun x : V => fB x) =ᵐ[outerPhys] (fun x => fG x) ∧
              ‖uB‖ ≤ ‖uG‖ ∧ ‖fB‖ ≤ ‖fG‖ ∧
              (∀ v, LocalTest outer v →
                (∫ x : V, inner ℝ (uB x) (Pcover v x) ∂outerPhys) =
                  ∫ x : V, inner ℝ (fB x) (v x) ∂outerPhys) ∧
              ∀ source : List (Fin 4) → Lp A 2 outerFlat,
                (fun x : V => source [] x) =ᵐ[outerFlat] (fun x => fB x) →
                (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k → ∀ v, LocalTest outer v →
                  (∫ x : V, inner ℝ (source (i :: word) x) (v x) ∂outerFlat) =
                    -(∫ x : V, inner ℝ (source word x) (deriv v i x) ∂outerFlat)) →
                ∃ jets : List (Fin 4) → Lp A 2 innerFlat,
                  (fun x : V => jets [] x) =ᵐ[innerFlat] (fun x => uB x) ∧
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k + 2 → ∀ v, LocalTest innerBall v →
                    (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂innerFlat) =
                      -(∫ x : V, inner ℝ (jets word x) (deriv v i x) ∂innerFlat)) ∧
                  ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ k + 2 →
                    ‖jets (List.ofFn i)‖ ≤ Creg * (‖uG‖ + ‖fG‖ +
                      ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖source (List.ofFn a)‖))


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedTactic false in
theorem the_original_inverse_and_its_same_cartan_corrected_source_give_quantitative_regular_higher_jets : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S hGeom hFlat hRegular P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime hTimeMeas
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model Jet0 Native0
    X _ _ _ Y hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit
    μ coeff D hζValue hν z₀ Kb B μb EndR EndH H V b freq readScalar ι TB hRot hι hNativeGraph
    hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb step cR
  obtain ⟨L₀,gR,gRef,L,LrefExt,hCartanSmooth,hL₀Core,hgRCore,hgRefCore,hL,hLref,hCompact,
      hFred,hRefFred,hRefCoker,hRange,hRefRange,hIndex,hRefIndex,
      R,Rfull,hR,hRfull,hInverse,hRight,hLeft,bound,hBound,hBoundRange,hBoundFull,hWeak⟩ :=
    OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation.the_actual_weighted_full_inverse_supplies_its_genuine_inhomogeneous_weak_equation
      S hGeom hFlat hRegular hFrames region r hOpen hDisj hRegion hTime hTimeMeas
        A aRef aH hAReal hAWeighted Aactual hAc DA model
        X Y hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
        hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit hζValue
        hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
        γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
  run_tac liftM (recordBoundary "EXACT_ORIGINAL_WEIGHTED_INVERSE_AND_CARTAN_SOURCE")
  refine ⟨L₀,gR,gRef,L,LrefExt,hCartanSmooth,hL₀Core,hgRCore,hgRefCore,hL,hLref,hCompact,
    hFred,hRefFred,hRefCoker,hRange,hRefRange,hIndex,hRefIndex,
    R,Rfull,hR,hRfull,hInverse,hRight,hLeft,bound,hBound,hBoundRange,hBoundFull,?_⟩
  intro val testAdj Test
  refine ⟨hWeak,?_⟩
  obtain ⟨_,hWeight,hPositive,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hPos (p : P) : 0 < S.weight p := (hPositive p).1
  let DAactual : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Aactual.val.val := hAc.symm ▸ DA
  let deltaActual := scalarNativeDeltaCore S.bundle S.adjoint g Aactual.val.val DAactual
  have hDelta : deltaActual = ΔA :=
    delta_of_transported_adjoint_connection S.bundle S.adjoint g Aactual.val.val Ac hAc DA
  have hAdjTest (v : Tensor 0) :
      (fun p => S.weight p • deltaActual (fun q => (S.weight q)⁻¹ • v q) p) = testAdj v := by
    change (fun p => S.weight p • deltaActual (fun q => (S.weight q)⁻¹ • v q) p) =
      (fun p => S.weight p • ΔA (fun q => (S.weight q)⁻¹ • v q) p)
    rw [hDelta]
  have hNormalize (k : ℕ) (z : W 0 k) (T : Tensor 0) (hT : Phys 0 k S.weight z T) :
      (fun p : P => val (fun q => (S.weight q)⁻¹ • T q) p) =ᵐ[μ]
        (fun p : P => z.val.ofLp 0 p) := by
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) T p)
      =ᵐ[μ] (fun p : P => S.weight p • z.val.ofLp 0 p) at hT
    have hRead : (fun p : P => val T p) =ᵐ[μ] (fun p : P => S.weight p • z.val.ofLp 0 p) := by
      simpa only [val, CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hT
    filter_upwards [hRead] with p hp
    have hScalar : val (fun q => (S.weight q)⁻¹ • T q) p = (S.weight p)⁻¹ • val T p :=
      (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff).map_smul _ _
    exact hScalar.trans (by rw [hp, smul_smul, inv_mul_cancel₀ (hPos p).ne', one_smul])
  run_tac liftM (recordBoundary "SAME_WEIGHTED_PHYSICAL_REALIZATION_AND_NORMALIZED_ZERO_SLOTS")
  intro a Vc Mat I0 W0 r0 A0 chart U read0 dir box
  obtain ⟨Lc,Rc,Uhat,hUhat,h0,hCompactChart,hInside,hρSmooth,hρPos,hφSmooth,hφPos,
      hMap,gram,lower,zero,hGramSmooth,hGramPos,hGram0,hLower,hZero,hOp,hΩ,
      radius,hRadius,hClosedBall,hHigher⟩ :=
    OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart.the_same_original_solution_and_source_give_the_actual_regular_chart_higher_weak_jets
      S hGeom hWeight hPos (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2) Aactual DAactual a
  run_tac liftM (recordBoundary "ONE_AGY53_CHART_AFFINE_DENSITY_AND_FIXED_RADIUS")
  let coord (x : Vc) := chart a + Lc x
  let phat (x : Vc) := S.weight (chart.symm (coord x))
  let Ω := chart.source ∩ chart ⁻¹' (coord '' Uhat)
  refine ⟨Lc,Rc,Uhat,hUhat,h0,hCompactChart,hInside,hρSmooth,hρPos,hφSmooth,hφPos,
    hMap,gram,lower,zero,hGramSmooth,hGramPos,hGram0,hLower,hZero,?_,hΩ,
    radius,hRadius,hClosedBall,?_⟩
  · intro T hT x hx
    have hPrimal := hOp T hT x hx
    have hComparison := congrArg
      (fun Δ => phat x • Rc (read0 (Δ (fun q => (S.weight q)⁻¹ • T q)) (coord x))) hDelta
    exact hPrimal.trans hComparison
  · intro rout hRout hRoutRadius outer innerBall outerFlat innerFlat outerPhys deriv LocalTest k
    obtain ⟨Creg,hCreg,hChartSolution⟩ := hHigher rout hRout hRoutRadius k
    refine ⟨Creg,hCreg,?_⟩
    intro y inv x cartan uval fval
    have hu : (fun p : P => val uval p) =ᵐ[μ] (fun p => (encX x).val.ofLp 0 p) :=
      hNormalize 2 (encX x) (readX x) (hPhysX x)
    have hf : (fun p : P => val fval p) =ᵐ[μ] (fun p => (y - gR cartan).val.ofLp 0 p) := by
      have h := hNormalize 0 (encY (y - gR cartan)) (readY (y - gR cartan)) (hPhysY (y - gR cartan))
      rw [hEncY] at h
      exact h
    have huMem : MemLp (val uval) 2 μ := (Lp.memLp ((encX x).val.ofLp 0)).ae_eq hu.symm
    have hfMem : MemLp (val fval) 2 μ := (Lp.memLp ((y - gR cartan).val.ofLp 0)).ae_eq hf.symm
    refine ⟨hu,hf,?_⟩
    have hNativeWeak (v : Tensor 0) (hv : Test Ω v) :
        MemLp (val v) 2 μ ∧
        MemLp (val (fun p => S.weight p • deltaActual (fun q => (S.weight q)⁻¹ • v q) p)) 2 μ ∧
        (∫ p : P, inner ℝ (val uval p)
          (val (fun q => S.weight q • deltaActual (fun q => (S.weight q)⁻¹ • v q) q) p) ∂(μ.restrict Ω)) =
        ∫ p : P, inner ℝ (val fval p) (val v p) ∂(μ.restrict Ω) := by
      obtain ⟨hvMem,hAdjMem,_,hIntegral⟩ := hWeak Ω hΩ v hv
      rw [hAdjTest v]
      refine ⟨hvMem,hAdjMem,?_⟩
      exact (restricted_pairing_eq_of_first_ae Ω (val (testAdj v)) hu).trans
        ((hIntegral y).trans (restricted_pairing_eq_of_first_ae Ω (val v) hf).symm)
    run_tac liftM (recordBoundary "IDENTICAL_ORIGINAL_WEAK_DATA_AND_THE_AGY53_HIGHER_JET_BOUND")
    exact hChartSolution uval fval huMem hfMem hNativeWeak

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_original_inverse_and_its_same_cartan_corrected_source_give_quantitative_regular_higher_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedInverseGainsTwoOrdersInItsSameRegularChart
