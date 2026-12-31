import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing

universe u


open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
open _root_.Topology
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1417:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1cef743e6e6d_B1417_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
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
              let testAdjRef := fun (v : Tensor 0) (q : P) =>
                S.weight q • Δref (fun p => (S.weight p)⁻¹ • v p) q;
              let Test := fun (U : Set P) (v : Tensor 0) =>
                CovariantSobolev.SmoothTensor ad v ∧
                ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0;
              ∀ (U : Set P), IsOpen U → ∀ (v : Tensor 0), Test U v →
                MemLp (val v) 2 μ ∧ MemLp (val (testAdj v)) 2 μ ∧ Test U (testAdj v) ∧
                MemLp (val (testAdjRef v)) 2 μ ∧ Test U (testAdjRef v) ∧
                ∀ y : Y,
                  let d := Rfull.symm y;
                  let x := (WithLp.ofLp d).1;
                  let c := (WithLp.ofLp d).2;
                  ((∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdj v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U)) ∧
                  (∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdjRef v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c - (L₀ - Nref) x).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_weighted_inverse_has_both_weak_equations_with_the_literal_connection_difference : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S hGeom hFlat hRegular P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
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
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime hTimeMeas
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model Jet0 Native0
    X _ _ _ Y hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit
    μ coeff D hζValue hν z₀ Kb B μb EndR EndH H V b freq readScalar ι TB hRot hι hNativeGraph
    hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb step cR

  obtain ⟨L₀,gR,gRef,L,LrefExt,hCartanSmooth,hL₀Core,hgRCore,hgRefCore,hL,hLref,hCompact,
      hFred,hRefFred,hRefCoker,hRange,hRefRange,hIndex,hRefIndex,
      R,Rfull,hR,hRfull,hInverse,hRight,hLeft,bound,hBound,hBoundRange,hBoundFull,hActual⟩ :=
    OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation.the_actual_weighted_full_inverse_supplies_its_genuine_inhomogeneous_weak_equation
      S hGeom hFlat hRegular hFrames region r hOpen hDisj hRegion hTime hTimeMeas
        A aRef aH hAReal hAWeighted Aactual hAc DA model
        X Y hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
        hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit hζValue
        hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
        γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
  run_tac liftM (recordBoundary "SAME_B1412_ACTUAL_FULL_INVERSE_AND_WEAK_FORM")


  obtain ⟨hWeight,_,hPositive,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let val (T : Tensor 0) (p : P) : Z :=
    CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff (T p)
  have hReadExact (y : Y) :
      val (readY y) =ᵐ[μ] (fun p => S.weight p • y.val.ofLp 0 p) := by
    have h := hPhysY y
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readY y) p)
      =ᵐ[μ] (fun p => S.weight p • (encY y).val.ofLp 0 p) at h
    rw [hEncY y] at h
    simpa only [val,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value,one_mul] using h
  have hNormalized (y : Y) (T : Tensor 0) (hT : ∀ᵐ p : P ∂μ, readY y p 0 = T p 0) :
      (fun p : P => y.val.ofLp 0 p) =ᵐ[μ] (fun p => (S.weight p)⁻¹ • val T p) := by
    filter_upwards [hReadExact y,hT] with p hp h
    have hTensor : readY y p = T p := by
      apply ContinuousMultilinearMap.ext
      intro z
      have hz : z = 0 := Subsingleton.elim _ _
      rw [hz]
      exact h
    have hValue : val (readY y) p = val T p :=
      congrArg (fun w => CFCMetricReadout.originalTensorReadout
        (V := AdjV) (p := 0) ad g p coeff w) hTensor
    change val (readY y) p = S.weight p • y.val.ofLp 0 p at hp
    rw [← hValue, hp, smul_smul, inv_mul_cancel₀ (hPositive p).1.ne', one_smul]
  have hNormCore (a : Core2) :
      (fun p : P => (Nref (liftCore a)).val.ofLp 0 p) =ᵐ[μ]
       (fun p => (S.weight p)⁻¹ • val (Δref (physicalCore a)) p) :=
    hNormalized _ _ (hNref a)
  have hNormCartan (c : ℝ) :
      (fun p : P => (gRef c).val.ofLp 0 p) =ᵐ[μ]
       (fun p => (S.weight p)⁻¹ • val (Δref (c • cR)) p) :=
    hNormalized _ _ (hgRefCore c)
  run_tac liftM (recordBoundary "SAME_REFERENCE_CORE_AND_CARTAN_COLUMN_NORMALIZED_READS")
  have hWeakRef :=
    OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm.the_same_original_extended_scalar_solution_has_the_actual_normalized_inhomogeneous_weak_form
      S hGeom (fun e : Bool => e = false) hWeight (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2)
        S.reference Dref X Y hY encX Nref hNormCore cR gRef LrefExt hNormCartan hLref
  run_tac liftM (recordBoundary "SAME_COMPLETED_REFERENCE_GREEN_IDENTITY")
  refine ⟨L₀,gR,gRef,L,LrefExt,hCartanSmooth,hL₀Core,hgRCore,hgRefCore,hL,hLref,hCompact,
    hFred,hRefFred,hRefCoker,hRange,hRefRange,hIndex,hRefIndex,
    R,Rfull,hR,hRfull,hInverse,hRight,hLeft,bound,hBound,hBoundRange,hBoundFull,?_⟩
  intro val' testAdj testAdjRef Test U hU v hv
  obtain ⟨hvMem,hAdjMem,hAdjTest,hActualEq⟩ := hActual U hU v hv
  obtain ⟨_,hRefMem,hRefTest,hRefEq,_⟩ := hWeakRef U hU v hv
  refine ⟨hvMem,hAdjMem,hAdjTest,hRefMem,hRefTest,?_⟩
  intro y d x c
  refine ⟨hActualEq y,?_⟩
  have hSolveInverse : L d = y := (hRfull d).symm.trans (Rfull.apply_symm_apply y)
  have hSum : L₀ x + gR c = y := (hL d).symm.trans hSolveInverse
  have hRefSource : Nref x = y - gR c - (L₀ - Nref) x := by
    rw [sub_apply, ← hSum]
    abel
  calc
    _ = ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val' v q) ∂(μ.restrict U) := hRefEq x
    _ = _ := by rw [hRefSource]


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_weighted_inverse_has_both_weak_equations_with_the_literal_connection_difference

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing
