import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedScalarDomainsCarryTheSameWeightedFullInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1431:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1431_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_b218cb5aa1d8_B1431_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


@[instance_reducible] private def uliftInner (X : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    InnerProductSpace ℝ (ULift.{u} X) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

section LiftProofs

variable {X : Type} {Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private def liftX : X ≃ₗᵢ[ℝ] ULift.{u} X :=
  (LinearIsometryEquiv.ulift ℝ X : ULift.{u} X ≃ₗᵢ[ℝ] X).symm

private theorem range_comp_equiv {E : Type} {F : Type u} {V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] F) (T : F →L[ℝ] V) :
    (T.comp e.toContinuousLinearMap).range = T.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨e.symm x, by simp⟩

private theorem index_comp_equiv {E : Type} {F : Type u} {V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] F) {T : F →L[ℝ] V} (hT : T.IsFredholm) :
    (T.comp e.toContinuousLinearMap).index = T.index := by
  have hE : Function.Bijective e.toContinuousLinearMap.toLinearMap := e.bijective
  have hIndex : e.toContinuousLinearMap.index = 0 := LinearMap.index_of_bijective hE
  rw [hT.index_comp e.isFredholm, hIndex, add_zero]

private theorem lift_compact (N0 : X →L[ℝ] Y) (Q : Y →L[ℝ] X)
    (hx : IsCompactOperator (ContinuousLinearMap.id ℝ X - Q.comp N0 : X →L[ℝ] X))
    (hy : IsCompactOperator (ContinuousLinearMap.id ℝ Y - N0.comp Q : Y →L[ℝ] Y)) :
    let e : X ≃L[ℝ] ULift.{u} X := liftX.toContinuousLinearEquiv
    let Nh := N0.comp e.symm.toContinuousLinearMap
    let Qh := e.toContinuousLinearMap.comp Q
    IsCompactOperator (ContinuousLinearMap.id ℝ (ULift.{u} X) - Qh.comp Nh :
      ULift.{u} X →L[ℝ] ULift.{u} X) ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nh.comp Qh : Y →L[ℝ] Y) := by
  intro e Nh Qh
  have hleft : (ContinuousLinearMap.id ℝ (ULift.{u} X) - Qh.comp Nh :
      ULift.{u} X →L[ℝ] ULift.{u} X) =
      e.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ X - Q.comp N0).comp
        e.symm.toContinuousLinearMap) := by
    ext x
    simp [Nh, Qh, e]
  have hright : (ContinuousLinearMap.id ℝ Y - Nh.comp Qh : Y →L[ℝ] Y) =
      ContinuousLinearMap.id ℝ Y - N0.comp Q := by
    ext y
    simp [Nh, Qh]
  rw [hleft, hright]
  exact ⟨(hx.comp_clm e.symm.toContinuousLinearMap).clm_comp e.toContinuousLinearMap, hy⟩


end LiftProofs

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_closed_native_scalar_pair_has_the_weighted_full_inverse_and_weak_equation :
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
    let Jet2 := ASDDomains.JetSpace S.measure 0 2;
    ∀ (X : Submodule ℝ Jet2) (Y : Submodule ℝ Jet0),
      IsClosed (X : Set Jet2) → (Y : Set Jet0) = Native0 →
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
      ∀ (N0 : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (N0 (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp N0 : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - N0.comp Qref : Y →L[ℝ] Y) →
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
          (∀ x : D, LrefExt x = N0 (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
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
              ∀ (U : Set P), IsOpen U → ∀ (v : Tensor 0), Test U v →
                MemLp (val v) 2 μ ∧ MemLp (val (testAdj v)) 2 μ ∧ Test U (testAdj v) ∧
                ∀ y : Y,
                  let d := Rfull.symm y;
                  let x := (WithLp.ofLp d).1;
                  let c := (WithLp.ofLp d).2;
                  (∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdj v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U)
 := by
  classical
  intro K disk ν omega S hGeom hFlat hReg P
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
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
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hBorel
    W Tensor Phys cyl off g ad region r hOpen hDisjoint hRegion hTime hTimeMeas
  intro A aRef aH hARef hAH Aref Dref Ac Aactual hConnection DA model
  intro Jet0 Native0 Jet2 X Y hClosedX hY encX encY readX readY
    hEncY hPhysX hPhysY hReadXlin hReadYlin Δref ΔA Core2 liftCore physicalCore hCore
    N0 Qref hRefAE hCompX hCompY ζ hZSmooth hZFrame hZNorm μ b Dactual hZTarget
  intro hν z₀ Kb B μb EndR EndH H V eb freq readScalar ι TB hI hIota hPhysical hModal
    γ hγ hδ hδγ hFreqZero hFreqGap color hc fR hNorm0 hRead0
  letI : IsClosed (X : Set Jet2) := hClosedX
  letI : CompleteSpace X := IsClosed.completeSpace_coe
  run_tac liftM (recordBoundary "SAME_CLOSED_NATIVE_DOMAINS_AND_PHYSICAL_CARTAN_GIVEN")
  have hInverseOnGeometry :=
    OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation.the_actual_weighted_full_inverse_supplies_its_genuine_inhomogeneous_weak_equation
      S hGeom hFlat hReg hBorel region r
      hOpen hDisjoint hRegion hTime hTimeMeas
      A aRef aH hARef hAH Aactual hConnection DA model
  run_tac liftM (recordBoundary "B1412_ON_THE_ACTUAL_RAW_AND_CONNECTION_DATA")
  -- B1412 quantifies its domain in the universe of the original bundle fibres.
  -- Use the canonical isometric lift internally and keep the original closed X.
  let Xh := ULift.{u} (↥X)
  letI : InnerProductSpace ℝ Xh := uliftInner (↥X)
  let eh : X ≃ₗᵢ[ℝ] Xh := liftX
  let e : X ≃L[ℝ] Xh := eh.toContinuousLinearEquiv
  let encXh : Xh ≃ₜ W 0 2 := Homeomorph.ulift.trans encX
  let readXh (x : Xh) : Tensor 0 := readX x.down
  let Nh : Xh →L[ℝ] Y := N0.comp e.symm.toContinuousLinearMap
  let Qh : Y →L[ℝ] Xh := e.toContinuousLinearMap.comp Qref
  have hPhysXh (x : Xh) : Phys 0 2 S.weight (encXh x) (readXh x) := hPhysX x.down
  have hReadXhlin (x y : Xh) (c : ℝ) :
      readXh (x+c•y) = readXh x+c•readXh y := hReadXlin x.down y.down c
  have hCoreh (a : Core2) :
      readXh (encXh.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a)) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a) := hCore a
  have hRefAEh (a : Core2) :
      ∀ᵐ q ∂μ, readY (Nh (encXh.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a))) q 0 =
        Δref (physicalCore a) q 0 := hRefAE a
  obtain ⟨hCompXh,hCompYh⟩ := lift_compact.{u} N0 Qref hCompX hCompY
  run_tac liftM (recordBoundary "CANONICAL_ULIFT_PRESERVES_THE_SAME_DOMAIN_READS_AND_DEFECTS")
  have hInverseOnDomains :=
    @hInverseOnGeometry Xh
      (inferInstanceAs (NormedAddCommGroup Xh))
      (inferInstanceAs (InnerProductSpace ℝ Xh))
      (inferInstanceAs (CompleteSpace Xh)) Y hY
  run_tac liftM (recordBoundary "B1412_ON_THE_SAME_NATIVE_HILBERT_DOMAIN_AND_TARGET")
  have hInverseOnPhysicalReads := hInverseOnDomains encXh encY readXh readY
    hEncY hPhysXh hPhysY hReadXhlin hReadYlin hCoreh
  run_tac liftM (recordBoundary "B1412_ON_THE_ACTUAL_PHYSICAL_CORE_AND_READS")
  have hInverseOnReferencePair := hInverseOnPhysicalReads Nh Qh
  have hInverseOnReference := hInverseOnReferencePair hRefAEh hCompXh hCompYh
  run_tac liftM (recordBoundary "B1412_ON_THE_LITERAL_REFERENCE_AND_BOTH_DEFECTS")
  have hInverseOnOperator := hInverseOnReference ζ hZSmooth hZFrame hZNorm hZTarget
  run_tac liftM (recordBoundary "B1412_ON_THE_SAME_CLOSED_SPACES_CARTAN_AND_PARAMETRIX")
  have hInverseOnSpectrum :=
    hInverseOnOperator hν z₀ eb freq readScalar ι TB hI hIota hPhysical hModal
      γ hγ hδ hδγ hFreqZero hFreqGap hc hNorm0 hRead0
  run_tac liftM (recordBoundary "B1412_ON_THE_SAME_NORMALIZED_SPECTRUM")
  obtain ⟨L₀h,gR,gRef,Lh,Lrefh,hCartanSmooth,hL₀Core,hgRCore,hgRefCore,hLh,hLrefh,
    hCompacth,hFredh,hRefFredh,hRefCokerh,hRangeh,hRefRangeh,hIndexh,hRefIndexh,hInverse⟩ :=
    hInverseOnSpectrum
  obtain ⟨Rh,Rfullh,hRh,hRfullh,hCompatibleh,_,_,hNormBounds⟩ := hInverse
  obtain ⟨Cbnd,hCbnd,hRangeNorm,hFullNorm,hWeak⟩ := hNormBounds
  run_tac liftM (recordBoundary "SAME_B1412_INVERSE_WITNESSES_AND_PHYSICAL_WEAK_FORM")
  let D := WithLp 2 (↥X × ℝ)
  let Dh := WithLp 2 (Xh × ℝ)
  let ehD : D ≃ₗᵢ[ℝ] Dh := eh.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℝ)
  let ed := ehD.toContinuousLinearEquiv
  let L₀ : X →L[ℝ] Y := L₀h.comp e.toContinuousLinearMap
  let L : D →L[ℝ] Y := Lh.comp ed.toContinuousLinearMap
  let LrefExt : D →L[ℝ] Y := Lrefh.comp ed.toContinuousLinearMap
  have hCoreL (a : Core2) :
      ∀ᵐ q ∂μ, readY (L₀ (encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a))) q 0 =
        ΔA (physicalCore a) q 0 := hL₀Core a
  have hL (x : D) : L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2 :=
    hLh (ehD x)
  have hLref (x : D) : LrefExt x = N0 (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2 :=
    hLrefh (ehD x)
  have hDiff : (L - LrefExt : D →L[ℝ] Y) =
      (Lh - Lrefh).comp ed.toContinuousLinearMap := by ext x; rfl
  have hCompact : IsCompactOperator (L - LrefExt : D →L[ℝ] Y) := by
    rw [hDiff]
    exact hCompacth.comp_clm ed.toContinuousLinearMap
  have hFred : L.IsFredholm := hFredh.comp ed.isFredholm
  have hRefFred : LrefExt.IsFredholm := hRefFredh.comp ed.isFredholm
  have hRangeEq : L.range = Lh.range := range_comp_equiv ed Lh
  have hRefRangeEq : LrefExt.range = Lrefh.range := range_comp_equiv ed Lrefh
  have hCoker : LrefExt.rangeᗮ = ⊥ := hRefRangeEq.symm ▸ hRefCokerh
  have hRange : L.range = ⊤ := hRangeEq.trans hRangeh
  have hRefRange : LrefExt.range = ⊤ := hRefRangeEq.trans hRefRangeh
  have hIndex : L.index = 0 := (index_comp_equiv ed hFredh).trans hIndexh
  have hRefIndex : LrefExt.index = 0 := (index_comp_equiv ed hRefFredh).trans hRefIndexh
  run_tac liftM (recordBoundary "ORIGINAL_WEIGHTED_OPERATORS_PRESERVE_BOTH_INDICES_AND_RANGES")
  let rangeCast : Lh.range ≃L[ℝ] L.range :=
    ContinuousLinearEquiv.ofEq _ _ hRangeEq.symm
  let R : D ≃L[ℝ] L.range := (ed.trans Rh).trans rangeCast
  let Rfull : D ≃L[ℝ] Y := ed.trans Rfullh
  have hR (x : D) : (R x : Y) = L x := hRh (ehD x)
  have hRfull (x : D) : Rfull x = L x := hRfullh (ehD x)
  have hCompatible (y : L.range) : Rfull.symm y.val = R.symm y := by
    change ehD.symm (Rfullh.symm y.val) = ehD.symm (Rh.symm (rangeCast.symm y))
    exact congrArg ehD.symm (hCompatibleh (rangeCast.symm y))
  have hRight : L.comp Rfull.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    exact (hRfull (Rfull.symm y)).symm.trans (Rfull.apply_symm_apply y)
  have hLeft : Rfull.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ D := by
    apply ContinuousLinearMap.ext
    intro x
    exact (congrArg Rfull.symm (hRfull x).symm).trans (Rfull.symm_apply_apply x)
  have hRangeNorm' (y : L.range) : ‖R.symm y‖ ≤ Cbnd * ‖y‖ := by
    change ‖ehD.symm (Rh.symm (rangeCast.symm y))‖ ≤ Cbnd * ‖y‖
    rw [ehD.symm.norm_map]
    exact hRangeNorm (rangeCast.symm y)
  have hFullNorm' (y : Y) : ‖Rfull.symm y‖ ≤ Cbnd * ‖y‖ := by
    change ‖ehD.symm (Rfullh.symm y)‖ ≤ Cbnd * ‖y‖
    rw [ehD.symm.norm_map]
    exact hFullNorm y
  run_tac liftM (recordBoundary "CANONICAL_DOWN_PRESERVES_THE_FULL_INVERSE_AND_BOUNDS")
  refine ⟨L₀,gR,gRef,L,LrefExt,hCartanSmooth,hCoreL,hgRCore,hgRefCore,hL,hLref,
    hCompact,hFred,hRefFred,hCoker,hRange,hRefRange,hIndex,hRefIndex,?_⟩
  refine ⟨R,Rfull,hR,hRfull,hCompatible,hRight,hLeft,?_⟩
  exact ⟨Cbnd,hCbnd,hRangeNorm',hFullNorm',hWeak⟩

run_cmd recordBoundary "SAME_FULL_WEIGHTED_INVERSE_AND_EXACT_PHYSICAL_Y_MINUS_GRC"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedScalarDomainsCarryTheSameWeightedFullInverse
