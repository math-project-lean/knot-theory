import KnotHolonomy.ProofExecution20261113.OriginalASDClosedRangeInverseHasTheSameActualIndexedReferenceExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDSameActualReferenceExtensionHasZeroOrthogonalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceIndexZeroSuppliesTheSameFullWeightedScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains
import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedCartanScalarOperatorHasItsNativeFullInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1405:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_91c44abaac03_B1405_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

@[instance_reducible]
private def liftedTargetInner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    InnerProductSpace ℝ (ULift.{u} F) where
  toNormedSpace := inferInstance
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm (𝕜 := ℝ) x.down y.down
  add_left x y z := InnerProductSpace.add_left (𝕜 := ℝ) x.down y.down z.down
  smul_left x y a := InnerProductSpace.smul_left (𝕜 := ℝ) x.down y.down a

open OriginalASDClosedRangeInverseHasTheSameActualIndexedReferenceExtension
open OriginalASDSameActualReferenceExtensionHasZeroOrthogonalCokernel
open OriginalASDReferenceIndexZeroSuppliesTheSameFullWeightedScalarInverse
open OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 24000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem the_same_original_weighted_cartan_extended_scalar_operator_has_an_actual_full_bounded_inverse :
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
              ∀ y : Y, ‖Rfull.symm y‖ ≤ C * ‖y‖


:= by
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

  obtain ⟨hWeight,_hWeightSmooth,_hWeightPos,hLift⟩ :=
    the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hFullLift (s : Completion.Surface disk) :
      ∃ f : Model 4 → ℝ,
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
          f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
        (∀ (k : ℤ) (z : Model 4),
          z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
            f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
        (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z) := by
    obtain ⟨f,hs,hv,hi,hp,_⟩ := hLift s
    exact ⟨f,hs,hv,hi,hp⟩
  have hYClosed : IsClosed (Y : Set Jet0) := by
    rw [hY]
    exact isClosed_closure
  letI : CompleteSpace Y := hYClosed.completeSpace_coe
  have hReadExact (y : Y) :
      (fun p : P => CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        ad g p coeff (readY y p)) =ᵐ[μ] (fun p => S.weight p • y.val.ofLp 0 p) := by
    have h := hPhysY y
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readY y) p)
      =ᵐ[μ] (fun p => S.weight p • (encY y).val.ofLp 0 p) at h
    rw [hEncY y] at h
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value,one_mul] using h
  run_tac liftM (recordBoundary "LITERAL_NATIVE_ZERO_JET_TARGET_AND_ACTUAL_WEIGHT")

  -- B1403 and B1395 use one universe for the two Hilbert carriers. The
  -- concrete target is lifted through its canonical linear isometry only.
  let YU := ULift.{u} Y
  letI : InnerProductSpace ℝ YU := liftedTargetInner
  let e : YU ≃ₗᵢ[ℝ] Y := LinearIsometryEquiv.ulift ℝ Y
  let down : YU →L[ℝ] Y := e.toContinuousLinearEquiv.toContinuousLinearMap
  let up : Y →L[ℝ] YU := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let encYU : YU ≃ₜ W 0 0 := e.toContinuousLinearEquiv.toHomeomorph.trans encY
  let readYU (y : YU) : Tensor 0 := readY (e y)
  let NrefU := up.comp Nref
  let QrefU := Qref.comp down
  have hPhysYU (y : YU) : Phys 0 0 S.weight (encYU y) (readYU y) := hPhysY (e y)
  have hLinearYU (x y : YU) (c : ℝ) : readYU (x+c•y) = readYU x+c•readYU y := by
    change readY (e (x+c•y)) = readY (e x)+c•readY (e y)
    rw [map_add,map_smul,hLinearY]
  have hNrefU (a : Core2) : ∀ᵐ p : P ∂μ,
      readYU (NrefU (liftCore a)) p 0 = Δref (physicalCore a) p 0 := by
    have he : readYU (NrefU (liftCore a)) = readY (Nref (liftCore a)) := by
      change readY (e (e.symm (Nref (liftCore a)))) = _
      rw [e.apply_symm_apply]
    rw [he]
    exact hNref a
  have hQxU : IsCompactOperator (ContinuousLinearMap.id ℝ X - QrefU.comp NrefU : X →L[ℝ] X) := by
    have he : QrefU.comp NrefU = Qref.comp Nref := by
      ext1 x
      change Qref (e (e.symm (Nref x))) = Qref (Nref x)
      rw [e.apply_symm_apply]
    rw [he]
    exact hQx
  have hQyU : IsCompactOperator
      (ContinuousLinearMap.id ℝ YU - NrefU.comp QrefU : YU →L[ℝ] YU) := by
    have he : ContinuousLinearMap.id ℝ YU - NrefU.comp QrefU =
        up.comp ((ContinuousLinearMap.id ℝ Y - Nref.comp Qref).comp down) := by
      ext1 y
      change y - e.symm (Nref (Qref (e y))) = e.symm (e y - Nref (Qref (e y)))
      rw [map_sub,e.symm_apply_apply]
    rw [he]
    exact (hQy.comp_clm down).clm_comp up
  obtain ⟨L₀U,gRU,gRefU,LU,LrefExtU,hSmooth,_hNormR,hZeroTop,hGradL2,hReadCore,hReadCartan,hReadRefCartan,
    hRefOff,hRefOn,hSplitU,hRefSplitU,hCompactU,hFredU,hFredRefU,hIndexU,hInjU,hInjRefU,
    RU,hRValueU,hRInverseU,hRBoundU⟩ :=
    the_same_actual_original_and_reference_extensions_share_one_cartan_column_and_closed_range_inverse
      S hGeom hFlat hWeight hFrames hFullLift region r hOpen hDisj hRegion hTime hTimeMeas
      A aRef aH hAReal hAWeighted Aactual hAc DA model X YU encX encYU readX readYU
      hPhysX hPhysYU hLinearX hLinearYU hCore NrefU QrefU hNrefU hQxU hQyU ζ hζ hPar hUnit
  run_tac liftM (recordBoundary "SAME_CLOSED_RANGE_INVERSE_AND_CARTAN_INDEXED_OPERATOR")

  let L₀ : X →L[ℝ] Y := down.comp L₀U
  let gR : ℝ →L[ℝ] Y := down.comp gRU
  let gRef : ℝ →L[ℝ] Y := down.comp gRefU
  let L : D →L[ℝ] Y := down.comp LU
  let LrefExt : D →L[ℝ] Y := down.comp LrefExtU
  have hSplit (x : D) : L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2 := by
    change e (LU x) = e (L₀U (WithLp.ofLp x).1) + e (gRU (WithLp.ofLp x).2)
    rw [hSplitU x,map_add]
  have hRefSplit (x : D) : LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2 := by
    change e (LrefExtU x) = Nref (WithLp.ofLp x).1 + e (gRefU (WithLp.ofLp x).2)
    rw [hRefSplitU x,map_add]
    change e (e.symm (Nref (WithLp.ofLp x).1)) + _ = _
    rw [e.apply_symm_apply]
  have hCompact : IsCompactOperator (L - LrefExt : D →L[ℝ] Y) := by
    have he : L - LrefExt = down.comp (LU - LrefExtU) := by
      ext1 x
      change e (LU x) - e (LrefExtU x) = e (LU x - LrefExtU x)
      rw [map_sub]
    rw [he]
    exact hCompactU.clm_comp down
  have hFred : L.IsFredholm := e.toContinuousLinearEquiv.isFredholm.comp hFredU
  have hFredRef : LrefExt.IsFredholm := e.toContinuousLinearEquiv.isFredholm.comp hFredRefU
  obtain ⟨hCokernel,hKill⟩ := the_actual_extended_reference_scalar_operator_has_trivial_orthogonal_cokernel
    S (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2) hGeom hFlat hRegular
    region r hOpen hDisj hRegion hTime hTimeMeas hν z₀ b freq readScalar ι TB hRot hι hNativeGraph
    hDiag γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb ζ hζ hPar
    (fun q hq => ⟨hUnit q hq,hζValue q hq⟩) hZeroTop hGradL2 hRefOff hRefOn
    Y hY X liftCore readY Nref gRef LrefExt hReadExact hNref hReadRefCartan hRefSplit
  have hKillU (y : YU) (hy : y ∈ LrefExtU.rangeᗮ) : y = 0 := by
    apply e.injective
    rw [map_zero]
    apply hKill
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x,rfl⟩
    change inner ℝ (e (LrefExtU x)) (e y) = 0
    rw [e.inner_map_map]
    exact (Submodule.mem_orthogonal LrefExtU.range y).mp hy _ ⟨x,rfl⟩
  run_tac liftM (recordBoundary "ACTUAL_REFERENCE_COKERNEL_VANISHES_ON_THE_CONCRETE_TARGET")

  obtain ⟨hRefTopU,_hRefIndexU,_hLIndexU,_hOrthU,hTopU,RfullU,hFullU,hSameU,hRightU,_hRightMapU,
    hLeftMapU,_hFullBoundU⟩ :=
    the_actual_reference_cokernel_vanishing_supplies_the_full_original_weighted_closed_range_inverse
      X YU LU LrefExtU hFredU hFredRefU hIndexU hInjU hInjRefU hKillU
      RU hRValueU hRInverseU hRBoundU
  have hSurj : Function.Surjective L := e.surjective.comp (LinearMap.range_eq_top.mp hTopU)
  have hSurjRef : Function.Surjective LrefExt := e.surjective.comp (LinearMap.range_eq_top.mp hRefTopU)
  have hTop : L.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hRefTop : LrefExt.range = ⊤ := LinearMap.range_eq_top.mpr hSurjRef
  have hIndex : L.index = 0 := LinearMap.index_of_bijective ⟨e.injective.comp hInjU,hSurj⟩
  have hRefIndex : LrefExt.index = 0 := LinearMap.index_of_bijective ⟨e.injective.comp hInjRefU,hSurjRef⟩
  have hRangeMap : LU.range.map e.toLinearEquiv.toLinearMap = L.range := by
    ext y
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨LU x,⟨x,rfl⟩,rfl⟩
  let eRange : LU.range ≃ₗᵢ[ℝ] L.range :=
    (e.submoduleMap LU.range).trans (LinearIsometryEquiv.ofEq _ _ hRangeMap)
  let R : D ≃L[ℝ] L.range := RU.trans eRange.toContinuousLinearEquiv
  let Rfull : D ≃L[ℝ] Y := RfullU.trans e.toContinuousLinearEquiv
  have hRValue (x : D) : (R x : Y) = L x := by
    change e ((RU x).val) = e (LU x)
    exact congrArg e (hRValueU x)
  have hFull (x : D) : Rfull x = L x := by
    change e (RfullU x) = e (LU x)
    exact congrArg e (hFullU x)
  have hSame (y : L.range) : Rfull.symm y.val = R.symm y := by
    have hval : e ((eRange.symm y).val) = y.val :=
      congrArg Subtype.val (eRange.apply_symm_apply y)
    have he : e.symm y.val = (eRange.symm y).val :=
      e.injective ((e.apply_symm_apply _).trans hval.symm)
    change RfullU.symm (e.symm y.val) = RU.symm (eRange.symm y)
    rw [he]
    exact hSameU (eRange.symm y)
  have hRightMap : L.comp Rfull.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    change e (LU (RfullU.symm (e.symm y))) = y
    rw [hRightU,e.apply_symm_apply]
  have hLeftMap : Rfull.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ D := by
    apply ContinuousLinearMap.ext
    intro x
    have he := DFunLike.congr_fun hLeftMapU x
    change RfullU.symm (LU x) = x at he
    change RfullU.symm (e.symm (e (LU x))) = x
    rw [e.symm_apply_apply]
    exact he
  obtain ⟨M,hM,hBoundU⟩ := hRBoundU
  have hBound (y : L.range) : ‖R.symm y‖ ≤ M * ‖y‖ := by
    change ‖RU.symm (eRange.symm y)‖ ≤ M * ‖y‖
    simpa only [eRange.symm.norm_map] using hBoundU (eRange.symm y)
  have hFullBound (y : Y) : ‖Rfull.symm y‖ ≤ M * ‖y‖ := by
    let yRange : L.range := ⟨y,by rw [hTop]; exact Submodule.mem_top⟩
    exact (congrArg norm (hSame yRange)).le.trans (hBound yRange)
  run_tac liftM (recordBoundary "SAME_RANGE_AND_FULL_INVERSE_TRANSPORT_BACK_TO_THE_LITERAL_TARGET")
  exact ⟨L₀,gR,gRef,L,LrefExt,hSmooth,hReadCore,hReadCartan,hReadRefCartan,hSplit,hRefSplit,hCompact,
    hFred,hFredRef,hCokernel,hTop,hRefTop,hIndex,hRefIndex,R,Rfull,hRValue,hFull,hSame,
    hRightMap,hLeftMap,M,hM,hBound,hFullBound⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedCartanScalarOperatorHasItsNativeFullInverse
