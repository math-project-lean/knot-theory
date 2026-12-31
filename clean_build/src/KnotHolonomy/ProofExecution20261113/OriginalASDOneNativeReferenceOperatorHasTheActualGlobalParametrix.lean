import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndBothActualNormalEndsGiveTheNativeScalarParametrix

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient Manifold Bundle KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOneNativeReferenceOperatorHasTheActualGlobalParametrix

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1415:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1415_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_7e5ff7bfaaca_B1415_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


private theorem transports_exact_subtype_values {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {S₁ S₂ : Set A} {T₁ T₂ : Set B}
    (encX : S₁ ≃ₜ S₂) (encY : T₁ ≃ₜ T₂)
    (hX : ∀ x, (encX x).val = x.val) (hY : ∀ y, (encY y).val = y.val)
    (N : S₁ → T₁) (a : S₂) (b : T₂) (x : S₁)
    (hOp : N (encX.symm a) = encY.symm b) (hx : x.val = a.val) :
    (N x).val = b.val := by
  have hx' : encX x = a := Subtype.ext ((hX x).trans hx)
  have hx'' : x = encX.symm a :=
    encX.injective (hx'.trans (encX.apply_symm_apply a).symm)
  rw [hx'',hOp]
  exact (hY (encY.symm b)).symm.trans
    (congrArg (fun y : T₂ => y.val) (encY.apply_symm_apply b))

run_cmd recordBoundary "EXACT_SUBTYPE_VALUE_TRANSPORT_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_open_ends_and_closed_native_pair_supply_the_same_reference_parametrix :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  ∀ hGeom : S.GeometryConditions,
  let reducible := fun e : Bool => e = false;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  S.BoundaryIsFlat →
  ∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) → ASDReference.BoundaryNormalForm ν ell S.boundary →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
  ∀ W : P → Set M,
    (∀ p : P, IsOpen (W p) ∧ p.val ∈ W p) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
      let Sob := fun k : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let ofCore := fun (k : ℕ) (a : Core k) => ASDDomains.ofCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k a;
      let Phys := fun (k : ℕ) (a : Sob k) (T : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
          g μ S.reference.val.val S.nativeAdjoint 0 k S.weight a T;
      let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
      let delta := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore S.bundle S.adjoint
        g S.reference.val.val S.nativeAdjoint;
      let phiDelta := fun (T : Tensor) (p : P) =>
        (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
  let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let baseVol := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
  let Color := SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
  let Modes := lp (fun _ : ℕ => ℂ) 2;
  let dt := (volume : Measure ℝ);
  let L := Lp (α := ℝ) Modes 2 dt;
  let δ := S.delta false;
  let χ := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
    let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
      (S.boundary e).property.1 (S.boundary e).property.2;
  ∀ (b : HilbertBasis ℕ ℂ Modes)
    (C : ∀ e, Modes ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)) (freq : Bool → ℕ → ℝ)
    (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → Modes →ₗ.[ℂ] Modes),
    (∀ e x, C e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C e x).snd,(C e x).fst)) →
    (∀ e, (H e).adjoint = H e) →
    (∀ e, IsClosed ((H e).graph : Set (EndH e × EndH e))) →
    (∀ e (x a y z : EndH e), (x,a) ∈ (H e).graph → (y,z) ∈ (H e).graph →
      inner ℝ a y = inner ℝ x z) →
    (∀ e (f : EndR e), (fun p => ι e f p) =ᵐ[baseVol e] fun p => FixedCone.zeroFormInclusion (f p)) →
    (∀ e j, 0 ≤ freq e j) →
    (∀ (e : Bool) (R : ℝ), Set.Finite {j : ℕ | freq e j ≤ R}) →
    let squared := fun (e : Bool) (x y : EndR e) =>
      ∃ h : EndH e, (ι e x,h) ∈ (H e).graph ∧ (h,ι e y) ∈ (H e).graph;
    (∀ e x y, (x,y) ∈ (TB e).graph ↔
      squared e (C e x).fst (C e y).fst ∧ squared e (C e x).snd (C e y).snd) →
    (∀ e x y, (x,y) ∈ (TB e).graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
  ∀ γ : ℝ, 0 < δ → δ < γ →
    (∀ e j, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
    let F := scalarFourierModes b;
    let τ := normalTimeFrequency;
  ∀ (T0 Tt Ttt Tww Bop : Bool → L →L[ℂ] L),
    (∀ e (f : L),
      let q := normalWeight freq e;
      let ang := fun a : ℝ × ℕ => freq e a.2;
      ((fun a => F (T0 e f) a) =ᵐ[ScalarModeMeasure] fun a => (q a : ℂ)⁻¹ * F f a) ∧
      ((fun a => F (Tt e f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
      ((fun a => F (Ttt e f) a) =ᵐ[ScalarModeMeasure] fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
      ((fun a => F (Tww e f) a) =ᵐ[ScalarModeMeasure] fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
      ((fun a => F (Bop e f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a)) →
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  ∃ (region : Bool → Set P) (readTime : Bool → P → ℝ)
    (p₀ : Bool → UnitS3 × Completion.PositiveTime),
    (∀ e, region e = (Subtype.val : P → Completion.Ambient disk) ⁻¹' (em e '' domain)) ∧
    Disjoint (region false) (region true) ∧
    (∀ e, IsOpen (region e)) ∧
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : em e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) ∧
    (∀ e q, readTime e q = OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk q.val) ∧
    (∀ e, Continuous (readTime e) ∧ Measurable (readTime e)) ∧
    (∀ e z (hz : em e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) ∧
    (∀ e, em e (p₀ e) ∉ Set.range (Completion.surfaceMap disk) ∧ (p₀ e).2.val = 2) ∧
    ∃ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
         (X : Set (Jet 2)) = Native 2 ∧ (Y : Set (Jet 0)) = Native 0 ∧
         IsClosed (X : Set (Jet 2)) ∧ IsClosed (Y : Set (Jet 0)) ∧
       ∃ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0)
         (N0 : X →L[ℝ] Y) (readX : X → Tensor) (readY : Y → Tensor),
         (∀ x, (encX x).val = x.val) ∧ (∀ y, (encY y).val = y.val) ∧
         (∀ x, Phys 2 (encX x) (readX x)) ∧ (∀ y, Phys 0 (encY y) (readY y)) ∧
         (∀ (x y : X) (c : ℝ), readX (x+c•y) = readX x+c•readX y) ∧
         (∀ (x y : Y) (c : ℝ), readY (x+c•y) = readY x+c•readY y) ∧
         (∀ a : Core 2,
           readX (encX.symm (ofCore 2 a)) = (fun p => S.weight p • a.val.val p) ∧
           CovariantSobolev.SmoothTensor ad (readX (encX.symm (ofCore 2 a)))) ∧
         (∀ a : Core 0, readY (encY.symm (ofCore 0 a)) = (fun p => S.weight p • a.val.val p)) ∧
         (∀ a : Core 2, ∃ b : Core 0,
           b.val.val = phiDelta a.val.val ∧ N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b)) ∧
(         ∀ a : Core 2, readY (N0 (encX.symm (ofCore 2 a))) =
           delta (fun p => S.weight p • a.val.val p)) ∧
         ∃ Qref : Y →L[ℝ] X,
           IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp N0 : X →L[ℝ] X) ∧
           IsCompactOperator (ContinuousLinearMap.id ℝ Y - N0.comp Qref : Y →L[ℝ] Y) ∧
    ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
      (∀ e z, endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
        bodyWeight (em e z) = Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2))) ∧
      (∀ x : M, x ∉ Set.range (em false) ∪ Set.range (em true) →
        bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
      ∃ (n : ℕ) (bodyCut : Fin n → P → ℝ)
        (Bbody : Fin n → Y →L[ℝ] X) (Bend : Bool → Y →L[ℝ] X)
        (CutX EX : Fin n → X →L[ℝ] X) (CutY EY : Fin n → Y →L[ℝ] Y)
        (EndX DX : Bool → X →L[ℝ] X) (EndY DY : Bool → Y →L[ℝ] Y),
        (∀ p : P,
          (∑ i, (bodyCut i p)^2) + (endWeight false p.val)^2 + (endWeight true p.val)^2 = 1) ∧
        (∀ i, CutX i - (Bbody i).comp N0 = EX i ∧ CutY i - N0.comp (Bbody i) = EY i ∧
          IsCompactOperator (EX i) ∧ IsCompactOperator (EY i)) ∧
        (∀ e, EndX e - (Bend e).comp N0 = DX e ∧ EndY e - N0.comp (Bend e) = DY e ∧
          IsCompactOperator (DX e) ∧ IsCompactOperator (DY e)) ∧
        (∀ (e : Bool) (a : Core 2) (x : X), x.val = coreJet 2 a →
          ∃ v : Core 2, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
            (EndX e x).val = coreJet 2 v) ∧
        (∀ (e : Bool) (a : Core 0) (y : Y), y.val = coreJet 0 a →
          ∃ v : Core 0, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
            (EndY e y).val = coreJet 0 v) ∧
        let Q := (∑ i : Fin n, Bbody i) + Bend false + Bend true;
        let Qx := ContinuousLinearMap.id ℝ X - Q.comp N0;
        let Qy := ContinuousLinearMap.id ℝ Y - N0.comp Q;
        Qref = Q ∧
        Qx = (∑ i : Fin n, EX i) + DX false + DX true ∧
        Qy = (∑ i : Fin n, EY i) + DY false + DY true ∧
        IsCompactOperator Qx ∧ IsCompactOperator Qy
:= by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom reducible hReg hFlat ell hEll hNormal ε hε hεSmall W hW
    Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan μ Core Native Jet coreJet
    Tensor Sob Core' ofCore Phys normalize delta phiDelta
    Kb em baseVol Color EndR EndH Modes dt L δ χ hν z₀ H
    b C freq ι TB hI hSelf hClosed hSym hIota hFreq hFinite squared hPhysical hModal
    γ hδ hγ hGap F τ T0 Tt Ttt Tww Bop hSymbols domain
  obtain ⟨region,readTime,p₀,hRegionValue,hDisjoint,hOpen,hRegion,hHeight,hTimeCM,hTime,hOrigin,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  have hTimeMeas (e : Bool) : Measurable (readTime e) := (hTimeCM e).2
  have hp₀ (e : Bool) : em e (p₀ e) ∉ Set.range (Completion.surfaceMap disk) ∧
      1 < (p₀ e).2.val := by
    refine ⟨(hOrigin e).1,?_⟩
    rw [(hOrigin e).2]
    norm_num
  run_tac liftM (recordBoundary "SAME_ACTUAL_OPEN_ENDS_HEIGHT_AND_TIME_TWO_ORIGINS")
  obtain ⟨X,Y,hX,hY,hClosedX,hClosedY,encX,encY,N0,readX,readY,hEncX,hEncY,
    hPhysX,hPhysY,hReadXlin,hReadYlin,hReadXCore,hReadYCore,hN0Core,hPointwise⟩ :=
    OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains.the_original_native_scalar_reference_uses_one_closed_domain_and_its_same_core_values
      S hGeom hFlat hReg hTan region readTime hOpen hRegion hTime hTimeMeas hAdj C hI b freq
  run_tac liftM (recordBoundary "SAME_CLOSED_NATIVE_SPACES_ENCODINGS_OPERATOR_AND_PHYSICAL_READS")
  have hN0 : ∀ a : Core 2, ∃ c : Core 0,
      c.val.val = phiDelta a.val.val ∧
        ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 c := by
    intro a
    obtain ⟨c,hc,hN⟩ := hN0Core a
    refine ⟨c,hc,?_⟩
    intro x hx
    have hx' : x.val = (ofCore 2 a).val := hx
    exact transports_exact_subtype_values encX encY hEncX hEncY N0
      (ofCore 2 a) (ofCore 0 c) x hN hx'
  run_tac liftM (recordBoundary "SAME_NATIVE_CORE_OUTPUT_IN_THE_ORIGINAL_JET_SUBTYPES")
  obtain ⟨endWeight,bodyWeight,hEndValues,hOutside,n,bodyCut,Bbody,Bend,CutX,EX,CutY,EY,
    EndX,DX,EndY,DY,hSquares,hBodyDef,hEndDef,hCutX,hCutY,hQx,hQy,hCompX,hCompY⟩ :=
    OriginalASDPhysicalBodyAndBothActualNormalEndsGiveTheNativeScalarParametrix.the_same_body_and_actual_normal_end_returns_give_the_global_native_scalar_parametrix
      S hGeom hReg hFlat ell hEll hNormal ε hε hεSmall W hW hAdj hTan X Y hX hY N0 hN0
      region readTime hOpen hRegion hTime hTimeMeas p₀ hp₀ hν z₀
      b C freq ι TB hI hSelf hClosed hSym hIota hFreq hFinite hPhysical hModal
      γ hδ hγ hGap T0 Tt Ttt Tww Bop hSymbols
  run_tac liftM (recordBoundary "ACTUAL_BODY_AND_BOTH_NORMAL_END_COMPACT_DEFECTS_RETURNED")
  let Qref : Y →L[ℝ] X := (∑ i : Fin n, Bbody i) + Bend false + Bend true
  refine ⟨region,readTime,p₀,hRegionValue,hDisjoint,hOpen,hRegion,hHeight,hTimeCM,hTime,hOrigin,
    X,Y,hX,hY,hClosedX,hClosedY,encX,encY,N0,readX,readY,hEncX,hEncY,hPhysX,hPhysY,
    hReadXlin,hReadYlin,hReadXCore,hReadYCore,hN0Core,hPointwise,
    Qref,hCompX,hCompY,?_⟩
  exact ⟨endWeight,bodyWeight,hEndValues,hOutside,n,bodyCut,Bbody,Bend,CutX,EX,CutY,EY,
    EndX,DX,EndY,DY,hSquares,hBodyDef,hEndDef,hCutX,hCutY,rfl,hQx,hQy,hCompX,hCompY⟩

run_cmd recordBoundary "LITERAL_QREF_SUM_AND_ALL_SAME_PHYSICAL_FIELDS_KERNELED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOneNativeReferenceOperatorHasTheActualGlobalParametrix
