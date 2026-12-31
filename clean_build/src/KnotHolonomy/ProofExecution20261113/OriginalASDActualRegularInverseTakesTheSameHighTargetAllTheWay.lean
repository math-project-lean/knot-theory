import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedInverseGainsTwoOrdersInItsSameRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularInverseHasItsSameShiftedHighSource
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTruncationCommutesWithTheSameThreePhysicalCutoffs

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularInverseTakesTheSameHighTargetAllTheWay

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1467:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5776cd5caf70_B1467_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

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


open KnotHolonomy.ProofExecution20261113
open scoped InnerProductSpace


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

private theorem tnorm_le_of_restriction {P V Z F : Type} [MeasurableSpace P] [MeasurableSpace V]
    [NormedAddCommGroup Z] [NormedAddCommGroup F] {μ : Measure P} {ν : Measure V}
    (Ω : Set P) (g : Lp F 2 ν) (u : Lp Z 2 μ) (f : P → Z)
    (h : f =ᵐ[μ] fun p => u p) (hn : eLpNorm (fun x : V => g x) 2 ν = eLpNorm f 2 (μ.restrict Ω)) :
    ‖g‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, hn, eLpNorm_congr_ae (ae_restrict_of_ae h)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem scale_read_add {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (P : A →ₗ[ℝ] B) (w t : ℝ) (x y : A) :
    P (w • (x + t • y)) = P (w • x) + t • P (w • y) := by
  rw [smul_add, smul_comm w t, map_add, P.map_smul t (w • y)]

private theorem normalized_weight_value {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (w : ℝ)
    (hw : w ≠ 0) (u : Z) : w⁻¹ • (w • u) = u := by
  rw [smul_smul, inv_mul_cancel₀ hw, one_smul]

private def continuous_l2_from_affine_read {X Z : Type*} {P : Type} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure P} (f : X → Lp Z 2 μ) (v : X → P → Z)
    (hf : Continuous f) (hread : ∀ x, (fun p => f x p) =ᵐ[μ] v x)
    (hadd : ∀ x y (b : ℝ) p, v (x + b • y) p = v x p + b • v y p) :
    X →L[ℝ] Lp Z 2 μ := by
  have hAffine (x y : X) (b : ℝ) : f (x + b • y) = f x + b • f y := by
    apply Lp.ext
    filter_upwards [hread (x + b • y), hread x, hread y, Lp.coeFn_add (f x) (b • f y),
      Lp.coeFn_smul b (f y)] with p hxy hx hy ha hb
    exact hxy.trans ((hadd x y b p).trans
      ((congrArg₂ (· + ·) hx (hb.trans (congrArg (b • ·) hy))).symm.trans ha.symm))
  have hZero : f 0 = 0 := by
    have h : f 0 = f 0 + f 0 := by simpa only [smul_zero, add_zero, one_smul] using hAffine 0 0 1
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  exact {
    toFun := f
    map_add' := fun x y => by simpa only [one_smul] using hAffine x y 1
    map_smul' := fun b y => by
      simpa only [zero_add, hZero, RingHom.id_apply] using hAffine 0 y b
    cont := hf }

set_option linter.unusedVariables false in
private theorem higher_sum_bound {k : ℕ} (v : List (Fin 4) → ℝ) (M : ℝ)
    (h : ∀ w, w.length ≤ k → v w ≤ M) :
    (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, v (List.ofFn a)) ≤
      (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, (1 : ℝ)) * M := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [one_mul]
    exact h (List.ofFn a) (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt)

run_cmd recordBoundary "NATIVE_ZERO_OPERATOR_AND_RESTRICTED_NORM"

private def literalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat → 4 ≤ S.order →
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
    let Native2 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 2;
    ∀ (X : Submodule ℝ Jet2) [CompleteSpace X]
      (Y : Submodule ℝ Jet0),
      (X : Set Jet2) = Native2 → (Y : Set Jet0) = Native0 →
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
          let innerBall := Metric.ball (0 : V) (rout / 2);
          let innerFlat := (volume : Measure V).restrict innerBall;
          let deriv := fun (f : V → A) (i : Fin 4) x => fderiv ℝ f x (d i);
          let LocalTest := fun (O : Set V) (v : V → A) =>
            ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
          let k := S.order - 1;
          let JetH := ASDDomains.JetSpace μ 0 k;
          let NativeH := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 k;
          ∀ (Yh : Submodule ℝ JetH), (Yh : Set JetH) = NativeH →
            ∀ toLow : Yh →L[ℝ] Y, (∀ y : Yh, (toLow y).val.ofLp 0 = y.val.ofLp 0) →
              ∃ Creg > (0 : ℝ), ∀ yHigh : Yh,
                let y := toLow yHigh;
                let inv := Rfull.symm y;
                let x := (WithLp.ofLp inv).1;
                let cartan := (WithLp.ofLp inv).2;
                let u := fun q : P => (S.weight q)⁻¹ • readX x q;
                let f := fun q : P => (S.weight q)⁻¹ • readY (y - gR cartan) q;
                ((fun q : P => val u q) =ᵐ[μ] fun q => (encX x).val.ofLp 0 q) ∧
                ((fun q : P => val f q) =ᵐ[μ] fun q => (y - gR cartan).val.ofLp 0 q) ∧
                ∃ jets : List (Fin 4) → Lp A 2 innerFlat,
                  (fun z : V => jets [] z) =ᵐ[innerFlat] (fun z => R (read0 u (coord z))) ∧
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < S.order+1 →
                    ∀ v, LocalTest innerBall v →
                      (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂innerFlat) =
                        -(∫ z : V, inner ℝ (jets word z) (deriv v i z) ∂innerFlat)) ∧
                  ∀ word, word.length ≤ S.order+1 →
                    ‖jets word‖ ≤ Creg * ‖yHigh‖)

run_cmd recordBoundary "EXACT_LITERAL_JUDGMENT"

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_regular_scalar_inverse_gains_the_required_two_orders_from_its_same_native_high_target :
    literalJudgment.{u} := by
  classical

  intro K disk ν omega S hGeom hFlat hOrderInput hRegular P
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
    Jet2 Native2 X _ Y hX hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζSmooth hPar hUnit
    μ coeff D hζValue hν z₀ Kb B μb EndR EndH H V b freq readScalar ι TB hRot hι hNativeGraph
    hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb step cR
  have hFramePar (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    have hvec : ![CovariantSobolev.tangentFrame q i] =
        (fun _ : Fin 1 => CovariantSobolev.tangentFrame q i) := by
      funext j
      fin_cases j
      rfl
    exact (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q vs) hvec).trans (hPar q hq _)
  let Xh := ULift.{u} (↥X)
  letI : InnerProductSpace ℝ Xh := uliftInner (↥X)
  let eh : X ≃ₗᵢ[ℝ] Xh := liftX
  let e : X ≃L[ℝ] Xh := eh.toContinuousLinearEquiv
  let encXh : Xh ≃ₜ W 0 2 := Homeomorph.ulift.trans encX
  let readXh (x : Xh) : Tensor 0 := readX x.down
  let Nh : Xh →L[ℝ] Y := Nref.comp e.symm.toContinuousLinearMap
  let Qh : Y →L[ℝ] Xh := e.toContinuousLinearMap.comp Qref
  have hPhysXh (x : Xh) : Phys 0 2 S.weight (encXh x) (readXh x) := hPhysX x.down
  have hReadXhlin (x y : Xh) (t : ℝ) :
      readXh (x+t•y) = readXh x+t•readXh y := hLinearX x.down y.down t
  have hCoreh (a : Core2) :
      readXh (encXh.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a)) =
        physicalCore a ∧ CovariantSobolev.SmoothTensor ad (physicalCore a) := hCore a
  have hRefAEh (a : Core2) :
      ∀ᵐ q ∂μ, readY (Nh (encXh.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a))) q 0 =
        Δref (physicalCore a) q 0 := hNref a
  obtain ⟨hCompXh,hCompYh⟩ := lift_compact.{u} Nref Qref hQx hQy
  run_tac liftM (recordBoundary "CANONICAL_LIFT_OF_THE_SAME_NATIVE_X_AND_READS")
  obtain ⟨L₀h,gR,gRef,Lh,Lrefh,hCartanSmooth,hL₀Core,hgRCore,hgRefCore,hLh,hLrefh,hCompacth,
      hFredh,hRefFredh,hRefCokerh,hRangeh,hRefRangeh,hIndexh,hRefIndexh,
      Rh,Rfullh,hRh,hRfullh,hCompatibleh,_,_,C,hC,hRangeNorm,hFullNorm,hData⟩ :=
    OriginalASDNativeWeightedInverseGainsTwoOrdersInItsSameRegularChart.the_original_inverse_and_its_same_cartan_corrected_source_give_quantitative_regular_higher_jets
      S hGeom hFlat hRegular hFrames region r hOpen hDisj hRegion hTime hTimeMeas
        A aRef aH hAReal hAWeighted Aactual hAc DA model
        Xh Y hY encXh encY readXh readY hEncY hPhysXh hPhysY hReadXhlin hLinearY
        hCoreh Nh Qh hRefAEh hCompXh hCompYh ζ hζSmooth hFramePar hUnit hζValue
        hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
        γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
  run_tac liftM (recordBoundary "SAME_B1421_INVERSE_CARTAN_AND_CHART_SELECTION")
  let Dh := WithLp 2 (Xh × ℝ)
  let ehD : D ≃ₗᵢ[ℝ] Dh := eh.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℝ)
  let ed := ehD.toContinuousLinearEquiv
  let L₀ : X →L[ℝ] Y := L₀h.comp e.toContinuousLinearMap
  let L : D →L[ℝ] Y := Lh.comp ed.toContinuousLinearMap
  let LrefExt : D →L[ℝ] Y := Lrefh.comp ed.toContinuousLinearMap
  have hCoreL (a : Core2) :
      ∀ᵐ q ∂μ, readY (L₀ (liftCore a)) q 0 = ΔA (physicalCore a) q 0 := hL₀Core a
  have hL (x : D) : L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2 :=
    hLh (ehD x)
  have hLref (x : D) : LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2 :=
    hLrefh (ehD x)
  have hDiff : (L - LrefExt : D →L[ℝ] Y) =
      (Lh - Lrefh).comp ed.toContinuousLinearMap := by ext x; rfl
  have hCompact : IsCompactOperator (L - LrefExt : D →L[ℝ] Y) :=
    hDiff.symm ▸ hCompacth.comp_clm ed.toContinuousLinearMap
  have hFred : L.IsFredholm := hFredh.comp ed.isFredholm
  have hRefFred : LrefExt.IsFredholm := hRefFredh.comp ed.isFredholm
  have hRangeEq : L.range = Lh.range := range_comp_equiv ed Lh
  have hRefRangeEq : LrefExt.range = Lrefh.range := range_comp_equiv ed Lrefh
  have hRefCoker : LrefExt.rangeᗮ = ⊥ := hRefRangeEq.symm ▸ hRefCokerh
  have hRange : L.range = ⊤ := hRangeEq.trans hRangeh
  have hRefRange : LrefExt.range = ⊤ := hRefRangeEq.trans hRefRangeh
  have hIndex : L.index = 0 := (index_comp_equiv ed hFredh).trans hIndexh
  have hRefIndex : LrefExt.index = 0 := (index_comp_equiv ed hRefFredh).trans hRefIndexh
  let rangeCast : Lh.range ≃L[ℝ] L.range := ContinuousLinearEquiv.ofEq _ _ hRangeEq.symm
  let R : D ≃L[ℝ] L.range := (ed.trans Rh).trans rangeCast
  let Rfull : D ≃L[ℝ] Y := ed.trans Rfullh
  have hR (x : D) : (R x : Y) = L x := hRh (ehD x)
  have hRfull (x : D) : Rfull x = L x := hRfullh (ehD x)
  have hInverse (y : L.range) : Rfull.symm y.val = R.symm y := by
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
  have hBoundRange (y : L.range) : ‖R.symm y‖ ≤ C * ‖y‖ := by
    change ‖ehD.symm (Rh.symm (rangeCast.symm y))‖ ≤ C * ‖y‖
    rw [ehD.symm.norm_map]
    exact hRangeNorm (rangeCast.symm y)
  have hBoundFull (y : Y) : ‖Rfull.symm y‖ ≤ C * ‖y‖ := by
    change ‖ehD.symm (Rfullh.symm y)‖ ≤ C * ‖y‖
    rw [ehD.symm.norm_map]
    exact hFullNorm y
  run_tac liftM (recordBoundary "EXACT_ORIGINAL_X_INVERSE_RANGE_INDEX_AND_NORM")
  refine ⟨L₀,gR,gRef,L,LrefExt,hCartanSmooth,hCoreL,hgRCore,hgRefCore,hL,hLref,hCompact,
    hFred,hRefFred,hRefCoker,hRange,hRefRange,hIndex,hRefIndex,
    R,Rfull,hR,hRfull,hInverse,hRight,hLeft,C,hC,hBoundRange,hBoundFull,?_⟩

  intro val testAdj Test
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  obtain ⟨hWeakGlobal, hReg⟩ := hData
  refine ⟨hWeakGlobal, ?_⟩
  obtain ⟨_,hWeight,hPositive,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hPos (p : P) : 0 < S.weight p := (hPositive p).1
  let DAactual : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Aactual.val.val := hAc.symm ▸ DA
  let deltaActual := scalarNativeDeltaCore S.bundle S.adjoint g Aactual.val.val DAactual
  have hDelta : deltaActual = ΔA :=
    delta_of_transported_adjoint_connection S.bundle S.adjoint g Aactual.val.val Ac hAc DA
  have hCartRead : ∀ᵐ p ∂μ, readY (gR 1) p 0 = deltaActual cR p 0 := by
    filter_upwards [hgRCore 1] with p hp
    exact hp.trans (congrArg (fun Q : Tensor 0 => ΔA Q p 0) (one_smul ℝ cR) |>.trans
      (congrArg (fun Δ : Tensor 0 → Tensor 0 => Δ cR p 0) hDelta.symm))
  let xZero (x : X) : Lp Z 2 μ := (encX x).val.ofLp 0
  let xRead (x : X) : P → Z := val (fun q => (S.weight q)⁻¹ • readX x q)
  have hxCont : Continuous xZero := by
    let pr : Jet2 →L[ℝ] Lp Z 2 μ := PiLp.proj (𝕜 := ℝ) 2
      (fun j : Fin 3 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) (0 : Fin 3)
    exact pr.continuous.comp (continuous_subtype_val.comp encX.continuous)
  have hxRead (x : X) : (fun p : P => xZero x p) =ᵐ[μ] xRead x := by
    have h := hPhysX x
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readX x) p)
      =ᵐ[μ] (fun p : P => S.weight p • xZero x p) at h
    have hV : val (readX x) =ᵐ[μ] (fun p => S.weight p • xZero x p) := by
      simpa only [val, CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul] using h
    filter_upwards [hV] with p hp
    let readPoint := CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff
    have hScale : xRead x p = (S.weight p)⁻¹ • val (readX x) p :=
      readPoint.map_smul (S.weight p)⁻¹ (readX x p)
    have hVal := congrArg (fun t : Z => (S.weight p)⁻¹ • t) hp
    exact (hScale.trans (hVal.trans (normalized_weight_value (S.weight p) (hPos p).ne' (xZero x p)))).symm
  have hxAffine (x y : X) (b : ℝ) (p : P) :
      xRead (x + b • y) p = xRead x p + b • xRead y p := by
    let readPoint := CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff
    have h := congrFun (hLinearX x y b) p
    change readX (x+b•y) p = readX x p + b • readX y p at h
    exact (congrArg (fun t => readPoint ((S.weight p)⁻¹ • t)) h).trans
      (scale_read_add readPoint (S.weight p)⁻¹ b (readX x p) (readX y p))
  let ZX := continuous_l2_from_affine_read xZero xRead hxCont hxRead hxAffine
  have hxBound (x : X) : ‖xZero x‖ ≤ ‖ZX‖ * ‖x‖ := ZX.le_opNorm x
  run_tac liftM (recordBoundary "ACTUAL_CONTINUOUS_LINEAR_ZERO_READ_OF_ENCX")
  intro a Vc Mat I0 W0 r0 A0 chart U read0 dir box
  obtain ⟨Lc,Rc,Uhat,hUhat,h0,hCompactChart,hInside,hρSmooth,hρPos,hφSmooth,hφPos,
      hMap,gram,lower,zero,hGramSmooth,hGramPos,hGram0,hLower,hZero,hOp,hΩ,
      radius,hRadius,hClosedBall,hHigher⟩ := hReg a
  refine ⟨Lc,Rc,Uhat,hUhat,h0,hCompactChart,hInside,hρSmooth,hρPos,hφSmooth,hφPos,
    hMap,gram,lower,zero,hGramSmooth,hGramPos,hGram0,hLower,hZero,hOp,hΩ,
    radius,hRadius,hClosedBall,?_⟩
  intro rout hRout hRoutRadius innerBall innerFlat deriv LocalTest k JetH NativeH Yh hYh toLow hLow
  let coord (z : Vc) := chart a + Lc z
  let qMap (z : Vc) := chart.symm (coord z)
  let ρ (z : Vc) := |LinearMap.det Lc.toLinearEquiv.toLinearMap| *
    AdjointCoordinateDensity.density S.completion g a (coord z)
  let physHat := ((volume : Measure Vc).restrict Uhat).withDensity (fun z => ENNReal.ofReal (ρ z))
  let Ω := chart.source ∩ chart ⁻¹' (coord '' Uhat)
  let outer := Metric.ball (0 : Vc) rout
  let outerFlat := (volume : Measure Vc).restrict outer
  let outerPhys := outerFlat.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hMaps : MapsTo coord Uhat U := fun z hz => (hInside (subset_closure hz)).1
  have hCloseRout : Metric.closedBall (0 : Vc) rout ⊆ Uhat :=
    (Metric.closedBall_subset_closedBall hRoutRadius.le).trans hClosedBall
  obtain ⟨Cjet,hCjet,hChartSolution⟩ := hHigher rout hRout hRoutRadius k
  obtain ⟨Csrc,hCsrc,_,_,_,hSource⟩ :=
    OriginalASDRegularInverseHasItsSameShiftedHighSource.the_actual_regular_chart_right_hand_side_is_the_same_high_target_minus_its_cartan_column
      S hGeom hWeight hPos region r hOpen hDisj hRegion hTime ζ hζSmooth
      (fun q hq => ⟨hUnit q hq,hPar q hq⟩) Aactual DAactual
      k X Y Yh hY hYh toLow hLow encY readY hEncY hPhysY hLinearY gR Rfull
      hCartRead a Lc Rc Uhat hUhat hMaps hρSmooth hρPos hMap rout hRout hCloseRout
  have hOuter : outer ⊆ Uhat := Metric.ball_subset_closedBall.trans hCloseRout
  have hNormMeasure : outerPhys = physHat.restrict outer := by
    change ((volume : Measure Vc).restrict outer).withDensity _ =
      (((volume : Measure Vc).restrict Uhat).withDensity _).restrict outer
    rw [restrict_withDensity Metric.isOpen_ball.measurableSet, Measure.restrict_restrict_of_subset hOuter]
  have hOuterρ : AEMeasurable ρ outerFlat :=
    aemeasurable_restrict_of_measurable_subtype Metric.isOpen_ball.measurableSet
      ((hρSmooth.continuousOn.mono hOuter).domRestrict.measurable)
  have hOuterAC : outerFlat ≪ outerPhys :=
    withDensity_absolutelyContinuous' hOuterρ.ennreal_ofReal (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Vc)) Metric.isOpen_ball.measurableSet] with z hz
      exact (ENNReal.ofReal_pos.mpr (hρPos z (hOuter hz))).ne')
  have hInOut : innerFlat ≤ outerFlat :=
    Measure.restrict_mono_set _ (Metric.ball_subset_ball (by linarith))
  run_tac liftM (recordBoundary "ACTUAL_POSITIVE_DENSITY_AND_FIXED_HIGH_SOURCE")
  let invC := C * ‖toLow‖
  let uC := ‖ZX‖ * invC
  let fC := ‖toLow‖ + ‖gR‖ * invC
  let sC := Csrc * (1 + invC)
  let count := ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, (1 : ℝ)
  have hInvC : 0 ≤ invC := mul_nonneg hC.le (norm_nonneg toLow)
  have huC : 0 ≤ uC := mul_nonneg (norm_nonneg ZX) hInvC
  have hfC : 0 ≤ fC := add_nonneg (norm_nonneg toLow) (mul_nonneg (norm_nonneg gR) hInvC)
  have hsC : 0 ≤ sC := mul_nonneg hCsrc.le (add_nonneg zero_le_one hInvC)
  have hCount : 0 ≤ count := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  let Creg := Cjet * (uC + fC + count * sC + 1)
  have hCreg : 0 < Creg := mul_pos hCjet (by
    have h0 := add_nonneg (add_nonneg huC hfC) (mul_nonneg hCount hsC)
    change 0 < uC + fC + count * sC + 1
    exact add_pos_of_nonneg_of_pos h0 zero_lt_one)
  have hOrder : k+2 = S.order+1 := by dsimp [k]; omega
  refine ⟨Creg, hCreg, ?_⟩
  intro yHigh y inv x cartan u f
  obtain ⟨hu, hf, uG, fG, huG, hfG, hui, hfi, _, uB, fB, huB, hfBrepr, _, _, _, hBuild⟩ :=
    hChartSolution y
  obtain ⟨_, source, _, hSourceWeak, _, _, _, hSourceBound, hSourceZero⟩ := hSource yHigh
  have hfB : (fun z : Vc => fB z) =ᵐ[outerPhys] (fun z => Rc (read0 f (coord z))) := by
    have hout : outerPhys ≤ physHat := hNormMeasure.symm ▸ Measure.restrict_le_self
    exact hfBrepr.trans (hfG.filter_mono (ae_mono hout))
  obtain ⟨jets, hJets0, hJetsWeak, hJetsBound⟩ :=
    hBuild source (hSourceZero fB hfB) (fun w i hm v hv => hSourceWeak w i hm v hv.1 hv.2.1 hv.2.2)
  have hReadOn : (fun z : Vc => uB z) =ᵐ[innerFlat] (fun z => Rc (read0 u (coord z))) := by
    have hout : outerPhys ≤ physHat := hNormMeasure.symm ▸ Measure.restrict_le_self
    exact ((hOuterAC.ae_eq (huB.trans (huG.filter_mono (ae_mono hout)))).filter_mono
      (ae_mono hInOut))
  have hLowB : ‖y‖ ≤ ‖toLow‖ * ‖yHigh‖ := toLow.le_opNorm yHigh
  have hInvB : ‖inv‖ ≤ invC * ‖yHigh‖ := calc
    _ ≤ C * ‖y‖ := hBoundFull y
    _ ≤ C * (‖toLow‖ * ‖yHigh‖) := mul_le_mul_of_nonneg_left hLowB hC.le
    _ = _ := by dsimp only [invC]; ring
  have hFst : ‖x‖ ≤ ‖inv‖ := WithLp.norm_fst_le (↥X) inv
  have hSnd : ‖cartan‖ ≤ ‖inv‖ := WithLp.norm_snd_le (↥X) inv
  have hx : ‖x‖ ≤ invC * ‖yHigh‖ := hFst.trans hInvB
  have hcartan : |cartan| ≤ invC * ‖yHigh‖ := by
    rw [← Real.norm_eq_abs]
    exact hSnd.trans hInvB
  have hUGNorm : ‖uG‖ ≤ uC * ‖yHigh‖ := calc
    _ ≤ ‖xZero x‖ := tnorm_le_of_restriction Ω uG (xZero x) (val u) hu hui
    _ ≤ ‖ZX‖ * ‖x‖ := hxBound x
    _ ≤ ‖ZX‖ * (invC * ‖yHigh‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg ZX)
    _ = _ := by dsimp only [uC]; ring
  have hFGNorm : ‖fG‖ ≤ fC * ‖yHigh‖ := calc
    _ ≤ ‖(y - gR cartan).val.ofLp 0‖ :=
      tnorm_le_of_restriction Ω fG ((y - gR cartan).val.ofLp 0) (val f) hf hfi
    _ ≤ ‖y - gR cartan‖ := PiLp.norm_apply_le (y - gR cartan).val 0
    _ ≤ ‖y‖ + ‖gR cartan‖ := norm_sub_le _ _
    _ ≤ ‖toLow‖ * ‖yHigh‖ + ‖gR‖ * (invC * ‖yHigh‖) := by
      refine add_le_add hLowB ((gR.le_opNorm cartan).trans ?_)
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hcartan (norm_nonneg gR)
    _ = _ := by dsimp only [fC]; ring
  have hSN (w : List (Fin 4)) (hw : w.length ≤ k) : ‖source w‖ ≤ sC * ‖yHigh‖ := calc
    _ ≤ Csrc * (‖yHigh‖ + |cartan|) := hSourceBound w hw
    _ ≤ Csrc * (‖yHigh‖ + invC * ‖yHigh‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖yHigh‖) hcartan) hCsrc.le
    _ = _ := by dsimp only [sC]; ring
  have hSum := higher_sum_bound (fun w => ‖source w‖) (sC * ‖yHigh‖) hSN
  refine ⟨hu,hf,jets,hJets0.trans hReadOn,?_,?_⟩
  · intro w i hwi v hv
    exact hJetsWeak w i (hOrder.symm ▸ hwi) v hv
  · intro w hw
    have hb := hJetsBound w.length w.get (hOrder.symm ▸ hw)
    rw [List.ofFn_get] at hb
    have hTotal : ‖uG‖ + ‖fG‖ + (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
        ‖source (List.ofFn a)‖) ≤ (uC + fC + count*sC + 1) * ‖yHigh‖ := by
      have hS := add_le_add (add_le_add hUGNorm hFGNorm) hSum
      exact hS.trans (by nlinarith only [norm_nonneg yHigh])
    exact hb.trans (by
      have h := mul_le_mul_of_nonneg_left hTotal hCjet.le
      simpa only [Creg, mul_assoc] using h)

run_cmd recordBoundary "SAME_REGULAR_INTERIOR_HIGH_JETS_AND_UNIFORM_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularInverseTakesTheSameHighTargetAllTheWay
