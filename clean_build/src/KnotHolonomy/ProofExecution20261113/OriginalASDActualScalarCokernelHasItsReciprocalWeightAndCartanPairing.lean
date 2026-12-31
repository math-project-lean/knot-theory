import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualScalarCokernelHasItsReciprocalWeightAndCartanPairing

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1356:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_17c617e5947f_B1356_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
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
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Z := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 0;
  let coef := fun (v : Tensor) (p : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g p ASDDomains.coefficientBasis (v p) : Z);
  let φ := S.weight;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (A : E.NativeConnection) (DA : ASDAdjoint.NativeAdjointConnection E J A),
    let Δ := scalarNativeDeltaCore E J g A DA;
    let D := WithLp 2 (X × ℝ);
    ∀ (readY : Y → Tensor) (cR : Tensor)
      (L0 : X →L[ℝ] Y) (gR : ℝ →L[ℝ] Y) (Lext : D →L[ℝ] Y),
      (∀ y : Y, (fun p : P => coef (readY y) p) =ᵐ[μ]
        fun p => φ p • zeroY y p) →
      (∀ (a : Core 2) (x : X), x.val = coreJet 2 a → ∀ᵐ p : P ∂μ,
        readY (L0 x) p 0 = Δ (fun q => φ q • a.val.val q) p 0) →
      (∀ c : ℝ, ∀ᵐ p : P ∂μ, readY (gR c) p 0 = Δ (c • cR) p 0) →
      (∀ d : D, Lext d = L0 d.fst + gR d.snd) →
      let dual := fun (y : Y) (p : P) => ((φ p)^2)⁻¹ • readY y p;
      let pair := fun (y : Y) (v : Tensor) (p : P) => inner ℝ (dual y p 0) (v p 0);
      let Test := fun (v : Tensor) => CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ ∀ p : P, p ∉ Kc → v p = 0;
      (∀ y : Y, (fun p : P => coef (dual y) p) =ᵐ[μ]
        fun p => (φ p)⁻¹ • zeroY y p) ∧
      (∀ y : Y, Integrable (pair y (Δ cR)) μ ∧
        (∫ p : P, pair y (Δ cR) p ∂μ) = inner ℝ y (gR 1)) ∧
      (∀ (y : Y) (a : Core 2) (x : X), x.val = coreJet 2 a →
        let v := fun p : P => φ p • a.val.val p;
        Integrable (pair y (Δ v)) μ ∧
          (∫ p : P, pair y (Δ v) p ∂μ) = inner ℝ y (L0 x)) ∧
      (∀ v : Tensor, Test v → ∃ (a : Core 2) (x : X),
        a.val.val = (fun p : P => (φ p)⁻¹ • v p) ∧ x.val = coreJet 2 a ∧
        ∀ y : Y, Integrable (pair y (Δ v)) μ ∧
          (∫ p : P, pair y (Δ v) p ∂μ) = inner ℝ y (L0 x)) ∧
      (∀ y : Y, y ∈ Lext.rangeᗮ ↔
        y ∈ L0.rangeᗮ ∧ (∫ p : P, pair y (Δ cR) p ∂μ) = 0) ∧
      (∀ y : Y, y ∈ L0.rangeᗮ →
        ∀ v : Tensor, Test v →
          (∫ p : P, pair y (Δ v) p ∂μ) = 0) ∧
      ∀ (χ : ℕ → P → ℝ),
        (∀ n, Measurable (χ n)) → (∀ n p, χ n p ∈ Icc (0 : ℝ) 1) →
        (∀ p : P, Tendsto (fun n => χ n p) atTop (𝓝 1)) →
        ∀ y : Y, Tendsto (fun n => ∫ p : P, χ n p * pair y (Δ cR) p ∂μ)
          atTop (𝓝 (inner ℝ y (gR 1)))


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

elab "nativeMetricSupport1356% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "nativeJetLocality1356%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDRegularLocalFunctionRestoresItsActualCompactCores"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "weighted_jets_zero_on_open")

private theorem mem_orthogonal_range_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : X →L[ℝ] Y) (y : Y) :
    y ∈ T.rangeᗮ ↔ ∀ x, inner ℝ y (T x) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h x
    exact h _ ⟨x,rfl⟩
  · rintro h _ ⟨x,rfl⟩
    exact h x


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_scalar_cokernel_is_the_reciprocal_weighted_weak_solution_with_cartan_constraint : literalOriginalJudgment.{u} := by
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
  intro E J g Aref Dref ad hGeom hReg Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan
    μ Core Native Jet coreJet X Y hX hY Tensor Z coef φ zeroY A DA Δ D
    readY cR L0 gR Lext hRead hCoreRead hColumn hExt dual pair Test
  let b := ASDDomains.coefficientBasis
  obtain ⟨_,hφ,hPos,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  have hNonzero (p : P) : φ p ≠ 0 := (hPos p).1.ne'
  have hInvSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (φ p)⁻¹) := hφ.inv₀ hNonzero
  have hCoefInner (T W : Tensor) (p : P) :
      inner ℝ (coef T p) (coef W p) = inner ℝ (T p 0) (W p 0) := by
    let I := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b
    calc
      _ = inner ℝ (I (T p 0)) (I (W p 0)) := by
        rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_unique]
        apply Finset.sum_congr rfl
        intro i hi
        apply congrArg₂ (inner ℝ)
        all_goals
          change CovariantSobolev.metricFiberCoefficient ad (V := Adj) b p (_ : Adj p) i =
            CovariantSobolev.metricFiberCoefficient ad (V := Adj) b p (_ : Adj p) i
          apply congrArg (fun w : Adj p => CovariantSobolev.metricFiberCoefficient ad b p w i)
          apply congrArg
          exact Subsingleton.elim _ _
      _ = _ := I.inner_map_map _ _
  have hHilbertPair (y z : Y) :
      inner ℝ y z = ∫ p : P, inner ℝ (zeroY y p) (zeroY z p) ∂μ := by
    change inner ℝ y.val z.val = _
    rw [PiLp.inner_apply]
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide,Finset.sum_singleton]
    exact L2.inner_def (𝕜 := ℝ) (zeroY y) (zeroY z)
  have hDual (y : Y) : (fun p : P => coef (dual y) p) =ᵐ[μ]
      fun p => (φ p)⁻¹ • zeroY y p := by
    filter_upwards [hRead y] with p hp
    have hValue : coef (dual y) p = ((φ p)^2)⁻¹ • coef (readY y) p :=
      (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b).map_smul _ _
    rw [hValue,hp]
    have he : ((φ p)^2)⁻¹ * φ p = (φ p)⁻¹ := by
      rw [pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (hNonzero p),mul_one]
    apply PiLp.ext
    intro i
    change ((φ p)^2)⁻¹ * (φ p * (zeroY y p).ofLp i) = (φ p)⁻¹ * (zeroY y p).ofLp i
    rw [← mul_assoc,he]
  have hPairRead (y z : Y) (T : Tensor)
      (hT : ∀ᵐ p : P ∂μ, readY z p 0 = T p 0) :
      Integrable (pair y T) μ ∧ (∫ p : P, pair y T p ∂μ) = inner ℝ y z := by
    have hCoefT : (fun p : P => coef T p) =ᵐ[μ] fun p => φ p • zeroY z p := by
      filter_upwards [hT,hRead z] with p hp hpCoef
      have he : T p = readY z p := by
        apply ContinuousMultilinearMap.ext
        intro args
        have hargs : args = 0 := Subsingleton.elim _ _
        rw [hargs]
        exact hp.symm
      change (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b) (T p) = _
      rw [he]
      exact hpCoef
    have hEq : pair y T =ᵐ[μ] (fun p : P => inner ℝ (zeroY y p) (zeroY z p)) := by
      filter_upwards [hDual y,hCoefT] with p hpDual hpT
      calc
        pair y T p = inner ℝ (coef (dual y) p) (coef T p) := (hCoefInner (dual y) T p).symm
        _ = _ := by
          rw [hpDual,hpT]
          let I := CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0
          change (∑ i : I, inner ℝ ((φ p)⁻¹ * (zeroY y p).ofLp i) (φ p * (zeroY z p).ofLp i)) =
            ∑ i : I, inner ℝ ((zeroY y p).ofLp i) ((zeroY z p).ofLp i)
          apply Finset.sum_congr rfl
          intro i hi
          let a := (zeroY y p).ofLp i
          let d := (zeroY z p).ofLp i
          change inner ℝ ((φ p)⁻¹ * a) (φ p * d) = inner ℝ a d
          simp only [Real.inner_apply]
          calc
            _ = ((φ p)⁻¹ * φ p) * (a * d) := by ring
            _ = _ := by rw [inv_mul_cancel₀ (hNonzero p),one_mul]
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) (zeroY y) (zeroY z)).congr hEq.symm,
      (integral_congr_ae hEq).trans (hHilbertPair y z).symm⟩
  have hCartan (y : Y) : Integrable (pair y (Δ cR)) μ ∧
      (∫ p : P, pair y (Δ cR) p ∂μ) = inner ℝ y (gR 1) :=
    hPairRead y (gR 1) (Δ cR) (by simpa only [one_smul] using hColumn (1 : ℝ))
  have hCorePair (y : Y) (a : Core 2) (x : X) (hx : x.val = coreJet 2 a) :
      let v := fun p : P => φ p • a.val.val p
      Integrable (pair y (Δ v)) μ ∧
        (∫ p : P, pair y (Δ v) p ∂μ) = inner ℝ y (L0 x) :=
    hPairRead y (L0 x) _ (hCoreRead a x hx)
  run_tac liftM (recordBoundary "SAME_L2_HILBERT_PAIRING_AND_RECIPROCAL_PHYSICAL_TENSOR")

  letI : IsLocallyFiniteMeasure μ :=
    (nativeMetricSupport1356% "actual_metric_volume_locally_finite") g μ hGeom.volume
  have makeCore (v : Tensor) (hSmooth : CovariantSobolev.SmoothTensor ad v)
      {Kc : Set P} (hKc : IsCompact Kc) (hvZero : ∀ p : P, p ∉ Kc → v p = 0) :
      ∃ a : Core 2, a.val.val = v := by
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v := by
      let Kamb : Set (Completion.Ambient disk) := Subtype.val '' Kc
      have hKamb : IsCompact Kamb := hKc.image continuous_subtype_val
      have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ Kamb := by
        intro x hx hx'
        obtain ⟨q,_,rfl⟩ := hx'
        exact q.property hx
      intro s
      let C := S.atlas.charts s
      let cover := ASDGeometry.uniformizingMap G ν C.chart
      let Uc := ASDGeometry.uniformizingSource G ν C.chart
      let F := originalActualOffAxisCoverTensor E J C 0 v
      have hUc : IsOpen Uc := ASDGeometry.uniformizingSource_isOpen G ν C.chart
      have hCover : ContinuousOn cover Uc :=
        C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
          (fun _ hz => hz)
      have hReadF := original_actual_off_axis_cover_tensor_full_value E J C 0 v
      have hOff := original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order) C 0 v hSmooth
      refine original_smooth_native_tensor_lift_is_orbifold E C 0 v F ?_ hReadF
      intro z hz
      by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
      · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
          by_contra h
          exact ho ⟨hz,h⟩
        have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ Kamb :=
          (hCover.continuousAt (hUc.mem_nhds hz)).tendsto.eventually
            (hKamb.isClosed.isOpen_compl.mem_nhds (hAxis _ hzAxis))
        have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
          filter_upwards [hlocal] with y hy
          by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
          · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y,hyOff⟩
            let q := ASDAdjoint.coverPoint ν C.chart y'
            have hq : q ∉ Kc := fun h => hy ⟨q,h,rfl⟩
            apply ContinuousMultilinearMap.ext
            intro args
            calc
              F y args = C.fiberIsometry y' (v q (fun i => ASDAdjoint.coverTangent ν C.chart y' (args i))) :=
                hReadF y' args
              _ = (0 : OriginalCoverTensorSpace 0) args := by rw [hvZero q hq]; simp
          · change originalActualOffAxisCoverTensor E J C 0 v y = 0
            simp [originalActualOffAxisCoverTensor,hyOff]
        exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt
    let readJet (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => (1 : ℝ)) v j
    have hMeas := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 v hSmooth (fun _ => 1) measurable_const
    have hJ (j : ℕ) : MemLp (readJet j) 2 μ := by
      let Zj := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
      letI : MeasurableSpace Zj := borel Zj
      letI : BorelSpace Zj := ⟨rfl⟩
      have hm : Measurable (readJet j) := hMeas j
      refine (nativeMetricSupport1356% "memLp_of_compact_norm") hm.aestronglyMeasurable ?_ hKc ?_
      · apply continuous_iff_continuousAt.mpr
        intro a
        let ca := extChartAt (𝓡 4) a
        let D := AdjointTensorChartReadout.chartDomain E J a
        let Uc := ca.source ∩ ca ⁻¹' D
        have hUc : Uc = ca.source ∩ (trivializationAt ad Adj a).baseSet :=
          AdjointTensorPhysicalChartGreen.chart_domain_preimage E J a
        have hUOpen : IsOpen Uc := by
          rw [hUc]
          exact (isOpen_extChartAt_source (I := 𝓡 4) a).inter (trivializationAt ad Adj a).open_baseSet
        have haU : a ∈ Uc := by
          rw [hUc]
          exact ⟨mem_extChartAt_source a,mem_baseSet_trivializationAt ad Adj a⟩
        let bF := stdOrthonormalBasis ℝ ad
        let vj := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref v hSmooth j
        let fr := AdjointTensorChartReadout.localReadout E J g a bF vj
        have hvj := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref v hSmooth j
        have hC : ContinuousOn (fun p => ‖fr (ca p)‖) Uc :=
          (AdjointTensorChartReadout.localReadout_smooth E J g a bF vj hvj).continuousOn.norm.comp
            ((continuousOn_extChartAt (I := 𝓡 4) a).mono inter_subset_left) (fun _ hp => hp.2)
        apply (hC.continuousAt (hUOpen.mem_nhds haU)).congr_of_eventuallyEq
        filter_upwards [hUOpen.mem_nhds haU] with p hp
        have hN := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b vj (ca p) hp.2
        have he := (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val b
          (fun _ => 1) v j p (vj p)
          (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref v hSmooth j p).symm)
        change readJet j p = _ at he
        simp only [one_smul] at he
        rw [he]
        have hinv : (extChartAt (𝓡 4) a).symm (ca p) = p := ca.left_inv hp.1
        rw [hinv] at hN
        exact hN.symm
      · intro p hp
        exact (nativeJetLocality1356%) g Dref.val b v hKc.isClosed.isOpen_compl hvZero j p hp
    exact ⟨⟨⟨v,hSmooth,fun j => hJ j.val⟩,hOrb⟩,rfl⟩
  have hTestPair (v : Tensor) (hv : Test v) : ∃ (a : Core 2) (x : X),
      a.val.val = (fun p : P => (φ p)⁻¹ • v p) ∧ x.val = coreJet 2 a ∧
      ∀ y : Y, Integrable (pair y (Δ v)) μ ∧
        (∫ p : P, pair y (Δ v) p ∂μ) = inner ℝ y (L0 x) := by
    obtain ⟨hSmoothV,Kc,hKc,hVzero⟩ := hv
    let aFun : Tensor := fun p => (φ p)⁻¹ • v p
    have hSmoothA : CovariantSobolev.SmoothTensor ad aFun :=
      original_smooth_scalar_mul_tensor E J (fun p : P => (φ p)⁻¹) hInvSmooth 0 v hSmoothV
    have hAzero (p : P) (hp : p ∉ Kc) : aFun p = 0 := by
      apply ContinuousMultilinearMap.ext
      intro args
      change (φ p)⁻¹ • v p args = (0 : Adj p)
      have he : v p args = 0 := by rw [hVzero p hp,zero_apply]
      rw [he]
      exact smul_zero ((φ p)⁻¹)
    obtain ⟨a,ha⟩ := makeCore aFun hSmoothA hKc hAzero
    let x : X := ⟨coreJet 2 a,by
      change coreJet 2 a ∈ (X : Set (Jet 2))
      rw [hX]
      exact subset_closure (mem_range_self a)⟩
    have hRecover : (fun p : P => φ p • a.val.val p) = v := by
      rw [ha]
      funext p
      change φ p • ((φ p)⁻¹ • v p) = v p
      rw [smul_smul,mul_inv_cancel₀ (hNonzero p),one_smul]
    refine ⟨a,x,ha,rfl,?_⟩
    intro y
    simpa only [hRecover] using hCorePair y a x rfl
  run_tac liftM (recordBoundary "COMPACT_TESTS_USE_THE_SAME_NATIVE_SECOND_ORDER_CORE")
  have hCokernel (y : Y) : y ∈ Lext.rangeᗮ ↔
      y ∈ L0.rangeᗮ ∧ (∫ p : P, pair y (Δ cR) p ∂μ) = 0 := by
    rw [mem_orthogonal_range_iff Lext y,mem_orthogonal_range_iff L0 y,(hCartan y).2]
    constructor
    · intro h
      constructor
      · intro x
        have hx := h (WithLp.toLp 2 (x,(0 : ℝ)))
        rw [hExt] at hx
        change inner ℝ y (L0 x + gR 0) = 0 at hx
        simpa only [map_zero,add_zero] using hx
      · have hc := h (WithLp.toLp 2 ((0 : X),(1 : ℝ)))
        rw [hExt] at hc
        change inner ℝ y (L0 0 + gR 1) = 0 at hc
        simpa only [map_zero,zero_add] using hc
    · rintro ⟨h,hC⟩ w
      have hReal (s : ℝ) : gR s = s • gR 1 := by
        calc
          gR s = gR (s • (1 : ℝ)) := by simp
          _ = _ := map_smul _ _ _
      rw [hExt,inner_add_right,h,hReal]
      rw [real_inner_smul_right y (gR 1) w.snd,hC,mul_zero,add_zero]
  have hWeak (y : Y) (hy : y ∈ L0.rangeᗮ) (v : Tensor) (hv : Test v) :
      (∫ p : P, pair y (Δ v) p ∂μ) = 0 := by
    obtain ⟨a,x,_,_,hx⟩ := hTestPair v hv
    exact (hx y).2.trans ((mem_orthogonal_range_iff L0 y).mp hy x)
  refine ⟨hDual,hCartan,hCorePair,hTestPair,hCokernel,hWeak,?_⟩
  intro χ hMeas hInterval hLimit y
  let f : P → ℝ := pair y (Δ cR)
  have hf : Integrable f μ := (hCartan y).1
  have hInt : Tendsto (fun n => ∫ p : P, χ n p * f p ∂μ) atTop
      (𝓝 (∫ p : P, f p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖f p‖)
      (fun n => (hMeas n).aestronglyMeasurable.mul hf.aestronglyMeasurable) hf.norm ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro p
      rw [norm_mul,Real.norm_of_nonneg (hInterval n p).1]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hInterval n p).2 (norm_nonneg (f p))
    · apply Eventually.of_forall
      intro p
      simpa only [one_mul] using (hLimit p).mul (tendsto_const_nhds (x := f p))
  have he : (∫ p : P, f p ∂μ) = inner ℝ y (gR 1) := (hCartan y).2
  rw [he] at hInt
  exact hInt


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_scalar_cokernel_is_the_reciprocal_weighted_weak_solution_with_cartan_constraint

end KnotHolonomy.ProofExecution20261113.OriginalASDActualScalarCokernelHasItsReciprocalWeightAndCartanPairing
