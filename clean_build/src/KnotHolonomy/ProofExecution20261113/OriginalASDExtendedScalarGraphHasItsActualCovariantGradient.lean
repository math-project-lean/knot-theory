import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarLaplacianHasItsActualCartanColumn

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1029:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0fbfba1c2d32_B1029_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1029" then
    IO.FS.withFile "B1029_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

private theorem transition_derivative_zero_outside (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  by_cases h : t < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (gt_mem_nhds h).mono fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
    exact he.deriv_eq.trans (deriv_const _ _)
  · have h' : 1 < t := lt_of_not_ge fun h' => ht ⟨le_of_not_gt h,h'⟩
    have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      (lt_mem_nhds h').mono fun _ hx => Real.smoothTransition.one_of_one_le hx.le
    exact he.deriv_eq.trans (deriv_const _ _)

private theorem bounded_weight_mul_memLp
    {P V : Type} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : P → ℝ) (hφ : AEStronglyMeasurable φ μ) (hle : ∀ q, ‖φ q‖ ≤ 1)
    (f : P → V) (hf : MemLp f 2 μ) :
    MemLp (fun q => φ q • f q) 2 μ := by
  apply hf.of_le_mul (c := 1) (hφ.smul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun q => by
    change ‖φ q • f q‖ ≤ 1 * ‖f q‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hle q) (norm_nonneg _)

private theorem bounded_bilinear_mul_memLp
    {P E F H : Type} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) (a : P → E) (f : P → F)
    (ha : MemLp a ∞ μ) (hf : MemLp f 2 μ) :
    MemLp (fun q => B (a q) (f q)) 2 μ := by
  obtain ⟨R, hR⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ B a ha
  have hEq : (fun q => R (hf.toLp f) q) =ᵐ[μ] fun q => B (a q) (f q) := by
    refine (hR (hf.toLp f)).trans ?_
    filter_upwards [hf.coeFn_toLp] with q hq
    exact congrArg (fun x => B (a q) x) hq
  exact (memLp_congr_ae hEq).mp (Lp.memLp (R (hf.toLp f)))

run_cmd recordBoundary "SCALAR_WEIGHT_AND_COMMUTATOR_L2_HELPERS"

set_option linter.style.haveILetI false in
private theorem native_scalar_first_jet_add_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T U : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a : ℝ) (q : ASDGeometry.Complement G)
        (v : TangentSpace (𝓡 4) q),
      let d := fun (W : ASDAdjoint.CovariantTensor E 0) => CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val W 1 q (fun _ => v);
      d (a • U) = a • d U ∧ d (T + a • U) = d T + a • d U := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g A D T U hT hU a q v d
  let σ : ASDAdjoint.Section E := fun p => T p 0
  let τ : ASDAdjoint.Section E := fun p => U p 0
  have hσ : ASDAdjoint.SmoothSection E J σ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hτ : ASDAdjoint.SmoothSection E J τ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J U hU
  have hc : ASDAdjoint.SmoothSection E J (a • τ) :=
    (contMDiff_const : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun _ : ASDGeometry.Complement G => a)).smul_section hτ
  have ha := D.val.isCovariantDerivativeOnUniv.smul_const a
    ((hτ q).mdifferentiableAt (by simp))
  have hsum := D.val.isCovariantDerivativeOnUniv.add (x := q)
    ((hσ q).mdifferentiableAt (by simp)) ((hc q).mdifferentiableAt (by simp))
  rw [ha] at hsum
  dsimp only [d]
  simp only [original_adjoint_scalar_first_native_jet_value E J]
  exact ⟨DFunLike.congr_fun ha v, DFunLike.congr_fun hsum v⟩

run_cmd recordBoundary "LITERAL_NATIVE_SCALAR_FIRST_JET_LINEAR_LAWS"


set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_extended_scalar_laplacian_and_covariant_gradient_share_one_domain :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z))
    →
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
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    ∀ (X Y : Type v)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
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
      ∃ (χR : P → ℝ),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χR ∧ tsupport χR ⊆ region false ∧
        (∀ p, 0 ≤ χR p ∧ χR p ≤ 1) ∧
        (∀ p, p ∉ region false → χR p = 0) ∧
        (∀ p ∈ region false, 3 ≤ r false p → χR p = 1) ∧
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          χR (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) ∧
        let cR : Tensor 0 := fun p => χR p • ζ p;
        let readD : D → Tensor 0 := fun x => readX (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
        ∃ (L₀ Lref Pert : X →L[ℝ] Y) (gR : ℝ →L[ℝ] Y) (L : D →L[ℝ] Y),
          CovariantSobolev.SmoothTensor Adj cR ∧
          MemLp (CovariantWeakSobolev.weightedTensor Adj g b (fun q => (S.weight q)⁻¹) (ΔA cR)) 2 μ ∧
          L₀ = Lref + Pert ∧
          (∀ x, CovariantSobolev.SmoothTensor Adj (readX x) →
            ∀ᵐ q ∂μ, readY (Lref x) q 0 = Δref (readX x) q 0 ∧
              readY (Pert x) q 0 = ΔA (readX x) q 0 - Δref (readX x) q 0 ∧
              readY (L₀ x) q 0 = ΔA (readX x) q 0) ∧
          (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
          (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) ∧
          (∀ x : D, CovariantSobolev.SmoothTensor Adj (readD x) →
            ∀ᵐ q ∂μ, readY (L x) q 0 = ΔA (readD x) q 0) ∧
          let rA := ASDDomains.coefficientDimension;
          let GradF := EuclideanSpace ℝ (Fin (4 * rA));
          let Mid := Lp GradF 2 μ;
          let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
          let J := fun z : Tensor 0 => CovariantSobolev.weightedJet Adj g DA.val b (fun _ => 1) z (1 : ℕ);
          let grad := fun (z : Tensor 0) (q : P) => KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry rA (J z q);
          let liftCore := fun (a : Core) => encX.symm
            (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a);
          ∃ (dX : X →L[ℝ] Mid) (dR : ℝ →L[ℝ] Mid) (dA : D →L[ℝ] Mid),
            (∀ x : D, dA x = dX (WithLp.ofLp x).1 + dR (WithLp.ofLp x).2) ∧
            (∀ t : Core, (fun q : P => dX (liftCore t) q) =ᵐ[μ]
              grad (fun q => S.weight q • t.val.val q)) ∧
            (∀ c : ℝ, (fun q : P => dR c q) =ᵐ[μ] grad (c • cR)) ∧
            (∀ (t : Core) (c : ℝ), (fun q : P => dA (WithLp.toLp 2 (liftCore t,c)) q) =ᵐ[μ]
              grad ((fun q => S.weight q • t.val.val q) + c • cR)) := by
  classical
  intro K disk ν omega S hGeom hFlat hW P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA ζ hζ hPar hUnit μ b D
  let E := S.bundle
  let Eadj := S.adjoint
  let φ := S.weight
  let := S.completion.ambientT2
  obtain ⟨χR, hχ, hχSupp, hχBound, hχOff, hχPlateau, hχTime, hLap⟩ :=
    OriginalASDExtendedScalarLaplacianHasItsActualCartanColumn.same_original_Cartan_cutoff_extends_the_actual_scalar_laplacian
      S hGeom hFlat hW hFrames hLift region r hOpen hDisj hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  refine ⟨χR, hχ, hχSupp, hχBound, hχOff, hχPlateau, hχTime, ?_⟩
  intro cR readD
  obtain ⟨L₀, Lref, Pert, gR, L, hcR, hLapInt, hLapSum, hLapReads, hL, hgR, hLread⟩ := hLap
  refine ⟨L₀, Lref, Pert, gR, L, hcR, hLapInt, hLapSum, hLapReads, hL, hgR, hLread, ?_⟩
  intro rA GradF Mid Core J grad liftCore
  run_tac liftM (recordBoundary "B1027_SAME_CARTAN_AND_LAPLACIAN_VALUES")

  let refJet := fun (z : Tensor 0) (n : ℕ) =>
    CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) z n
  obtain ⟨Λ, _, hAmbient, hCutData⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region r hOpen hDisj hRegion hTime
  obtain ⟨hCuts, _, _, _, hCartanCut⟩ := hCutData
  let cut : P → ℝ := fun q => Λ false 2 q.val
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hCut := hCuts false 2 h2
  have hCutSupp : tsupport cut ⊆ region false := hCut.2.1
  have hCutEq : cut = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      exact ((hAmbient false 2 h2).2.1 z).trans (hχTime z hz ht).symm
    · have hz : cut q = 0 :=
        notMem_support.mp (fun h => hq (hCutSupp (subset_tsupport _ h)))
      exact hz.trans (hχOff q hq).symm
  let slab := {q : P | q ∈ region false ∧ r false q ∈ Icc (2 : ℝ) 3}
  have hDCut (q : P) (hq : q ∉ slab) : mvfderiv (𝓡 4) cut q = 0 := by
    by_cases hqr : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hqr
      obtain ⟨V,hV⟩ := original_actual_endVector_is_continuous_linear_equivalence S.completion false z hz
      ext v
      have hv : ASDGeometry.endVector S.completion false z hz (V.symm v) = v :=
        (hV _).symm.trans (V.apply_symm_apply v)
      have hs : z.2.val - 2 ∉ Icc (0 : ℝ) 1 := by
        intro hs
        exact hq ⟨hqr, by
          rw [hTime false z hz ht]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      have hread := hCut.2.2.2.2.2 z hz ht (V.symm v)
      change mvfderiv (𝓡 4) cut (ASDGeometry.endPoint S.completion false z hz)
        (ASDGeometry.endVector S.completion false z hz (V.symm v)) =
          deriv Real.smoothTransition (z.2.val-2) * (V.symm v).2 at hread
      rw [hv, transition_derivative_zero_outside _ hs, zero_mul] at hread
      exact hread
    · have hz : cut =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hqr (hCutSupp h))
      have hd := hz.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      calc
        _ = mvfderiv (𝓡 4) (fun _ : P => (0 : ℝ)) q := by
          ext v
          exact DFunLike.congr_fun hd v
        _ = 0 := mvfderiv_const 0
  have hCutRef (q : P) (v : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt Adj g Dref.val cR 1 q ![v] =
        mvfderiv (𝓡 4) cut q v • ζ q 0 := by
    have hj := (hCartanCut ζ hζ hPar).2.2.2 q v
    change CovariantSobolev.jetAt Adj g Dref.val (fun p => cut p • ζ p) 1 q ![v] =
      mvfderiv (𝓡 4) cut q v • ζ q 0 at hj
    have he : (fun p => cut p • ζ p) = cR := by rw [hCutEq]
    rwa [he] at hj
  have hRefOff (q : P) (hq : q ∉ slab) : refJet cR 1 q = 0 := by
    apply PiLp.ext
    intro idx
    change (Fin 1 → Fin 4) × Fin rA at idx
    let v := CovariantSobolev.metricFrame g q (idx.1 0)
    have hv : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (idx.1 j)) = ![v] := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    change 1 * CovariantSobolev.metricFiberCoefficient Adj b q
      (CovariantSobolev.jetAt Adj g Dref.val cR 1 q
        (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = 0
    have hj : CovariantSobolev.jetAt Adj g Dref.val cR 1 q
        (fun j => CovariantSobolev.metricFrame g q (idx.1 j)) = 0 := by
      calc
        _ = CovariantSobolev.jetAt Adj g Dref.val cR 1 q ![v] :=
          congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
            CovariantSobolev.jetAt Adj g Dref.val cR 1 q vs) hv
        _ = mvfderiv (𝓡 4) cut q v • ζ q 0 := hCutRef q v
        _ = 0 := by rw [hDCut q hq]; simp
    calc
      _ = 1 * CovariantSobolev.metricFiberCoefficient Adj b q (0 : AdjV q) idx.2 :=
        congrArg (fun x : AdjV q => 1 * CovariantSobolev.metricFiberCoefficient Adj b q x idx.2) hj
      _ = 0 := by simp [CovariantSobolev.metricFiberCoefficient]
  obtain ⟨_, _, _, _, hSlab, M, hM, hMbd⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region r hOpen hRegion hTime
  have hSlabEq : μ slab = μ {q : P | q ∈ region false ∧ r false q ∈ Icc (3 : ℝ) 4} := by
    change S.measure {q : P | q ∈ region false ∧ r false q ∈ Icc (2 : ℝ) 3} =
      S.measure {q : P | q ∈ region false ∧ r false q ∈ Icc (3 : ℝ) 4}
    rw [hSlab false 2 3 (by norm_num) (by norm_num), hSlab false 3 4 (by norm_num) (by norm_num)]
    norm_num [Real.volume_Icc]
  have hSlabFin : μ slab < ⊤ := by
    rw [hSlabEq]
    exact (by simpa only [Nat.cast_zero, add_zero] using hMbd false 0 : μ {q : P | q ∈ region false ∧
      r false q ∈ Icc (3 : ℝ) 4} ≤ M).trans_lt hM
  obtain ⟨χ, _, hχSupport, hχTail, hCartan⟩ :=
    OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm.same_original_cartan_time_cutoff_has_its_actual_reference_laplacian_and_bounds
      S hGeom hW hFrames region r hOpen hDisj hRegion hTime
  have hχEq : χ = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      exact (hχTail z hz ht).trans (hχTime z hz ht).symm
    · have hz : χ q = 0 :=
        notMem_support.mp (fun h => hq (hχSupport (subset_tsupport _ h)))
      exact hz.trans (hχOff q hq).symm
  have hRefInf : MemLp (refJet cR 0) ∞ μ ∧ MemLp (refJet cR 1) ∞ μ := by
    have hRead := hCartan ζ hζ hPar hUnit
    change CovariantSobolev.SmoothTensor Adj (fun q => χ q • ζ q) ∧
      MemLp (refJet (fun q => χ q • ζ q) 0) ∞ μ ∧
      MemLp (refJet (fun q => χ q • ζ q) 1) ∞ μ ∧ _ at hRead
    rw [hχEq] at hRead
    exact ⟨hRead.2.1, hRead.2.2.1⟩
  have hT1Inf : MemLp (refJet cR 1) ∞ μ := hRefInf.2
  have hT0Inf : MemLp (refJet cR 0) ∞ μ := hRefInf.1
  have hT1L2 : MemLp (refJet cR 1) 2 μ :=
    hT1Inf.mono_exponent_of_measure_support_ne_top hRefOff hSlabFin.ne le_top
  run_tac liftM (recordBoundary "SAME_FIRST_REFERENCE_CARTAN_JET_ON_FINITE_PHYSICAL_SLAB")

  let aNorm : Tensor 1 := fun q => (φ q)⁻¹ • aRef q
  let read0 (degree : ℕ) (T : Tensor degree) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := AdjV) Adj g q b (T q)
  have hZeroRead (degree : ℕ) (T : Tensor degree) (q : P) :
      CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T 0 q = read0 degree T q := by
    apply PiLp.ext
    intro idx
    simp only [read0, CFCMetricReadout.originalTensorReadout_full_value,
      CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self, PiLp.toLp_apply, one_mul] <;> rfl
  have hφ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hφB (q : P) : ‖φ q‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs,abs_of_pos (hPos q)] using (hW.1.2.1 q).2
  have hSmoothA : CovariantSobolev.SmoothTensor Adj aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E Eadj model Aref Dref aRef DA
  have hA0L2 : MemLp (read0 1 aNorm) 2 μ := by
    have hZero : CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) aNorm 0 =
        read0 1 aNorm := funext (hZeroRead 1 aNorm)
    rw [← hZero]
    exact (OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets.same_smooth_normalized_physical_value_has_all_its_actual_closure_jets
      S hGeom 1 S.order φ hφ hPos aH aRef hSmoothA hAWeighted
      ⟨0, by have := hGeom.order_admissible; omega⟩).2
  have hAL2 : MemLp (read0 1 aRef) 2 μ := by
    have hm : AEStronglyMeasurable φ μ := hφ.continuous.measurable.aestronglyMeasurable
    apply (memLp_congr_ae ?_).mp (bounded_weight_mul_memLp φ hm hφB _ hA0L2)
    exact Eventually.of_forall fun q => by
      have hq : φ q • aNorm q = aRef q := by
        change φ q • ((φ q)⁻¹ • aRef q) = aRef q
        rw [smul_smul, mul_inv_cancel₀ (hPos q).ne', one_smul]
      calc
        φ q • read0 1 aNorm q =
            CFCMetricReadout.originalTensorReadout (V := AdjV) Adj g q b (φ q • aNorm q) :=
          (map_smul _ _ _).symm
        _ = read0 1 aRef q := congrArg _ hq
  have hCLinfty : MemLp (read0 0 cR) ∞ μ := by
    have he : refJet cR 0 = read0 0 cR := funext (hZeroRead 0 cR)
    exact he ▸ hT0Inf
  let C := originalCFCOneFormCommutatorBilinear rA b
  let comm := fun q : P => C (read0 1 aRef q) (read0 0 cR q)
  have hComm : MemLp comm 2 μ :=
    bounded_bilinear_mul_memLp C.flip (read0 0 cR) (read0 1 aRef) hCLinfty hAL2
  have hActual (q : P) : J cR q - refJet cR 1 q = comm q :=
    (congrArg₂ (fun a b => a - b)
      (original_unweighted_native_smooth_jet_is_original_CFC_readout E Eadj g Ac DA 0 cR hcR 1 q)
      (original_unweighted_native_smooth_jet_is_original_CFC_readout E Eadj g Aref Dref 0 cR hcR 1 q)).trans
    (original_actual_scalar_first_CFC_jet_difference_is_same_fixed_bilinear_value
      E Eadj g Aref Dref aRef DA cR hcR q)
  have hJcR : MemLp (J cR) 2 μ := by
    refine (memLp_congr_ae ?_).mp (hComm.add hT1L2)
    exact Eventually.of_forall fun q => (sub_eq_iff_eq_add.mp (hActual q)).symm
  run_tac liftM (recordBoundary "ACTUAL_PERTURBED_CARTAN_FIRST_JET_IN_L2")

  obtain ⟨N,hN⟩ := same_original_raw_actual_DA_weighted_gradient_on_same_scalar_core
    S hGeom hW (fun a => (hFrames a).2.2.2) hLift region hOpen hRegion
    aRef aH hAWeighted DA 2 (by norm_num) X encX readX hPhysX hLinearX
  obtain ⟨dX,hdX⟩ := original_scalar_gradient_CLM_has_actual_final_Mid_values μ rA N
  let iso := originalScalarGradientCoefficientIsometry rA
  let gradL := iso.toContinuousLinearEquiv.toContinuousLinearMap
  have hReadX (t : Core) : (fun q : P => dX (liftCore t) q) =ᵐ[μ]
      grad (fun q => φ q • t.val.val q) := by
    filter_upwards [hdX (liftCore t), hN t] with q hd hn
    exact hd.trans (congrArg iso hn)
  have hGradL2 : MemLp (grad cR) 2 μ := gradL.comp_memLp' hJcR
  let yR : Mid := hGradL2.toLp (grad cR)
  let dR : ℝ →L[ℝ] Mid := (ContinuousLinearMap.id ℝ ℝ).smulRight yR
  let dA : D →L[ℝ] Mid := dX.comp (WithLp.fstL 2 ℝ X ℝ) + dR.comp (WithLp.sndL 2 ℝ X ℝ)
  have hReadDA (x : D) : dA x = dX (WithLp.ofLp x).1 + dR (WithLp.ofLp x).2 := rfl
  have hGradLinear (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T) (c : ℝ)
      (q : P) : grad (c • cR) q = c • grad cR q ∧
        grad (T + c • cR) q = grad T q + c • grad cR q := by
    have hj : J (c • cR) q = c • J cR q ∧
        J (T + c • cR) q = J T q + c • J cR q := by
      constructor <;> (apply PiLp.ext; intro idx; change (Fin 1 → Fin 4) × Fin rA at idx)
      all_goals
        let v := CovariantSobolev.metricFrame g q (idx.1 0)
        have he : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (idx.1 j)) = fun _ => v :=
          funext fun j => congrArg (fun k => CovariantSobolev.metricFrame g q (idx.1 k))
            (Subsingleton.elim j 0)
        let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
        let d (W : Tensor 0) : AdjV q :=
          CovariantSobolev.jetAt Adj g DA.val W 1 q (fun _ => v)
        have hValue (W : Tensor 0) : J W q idx = R (d W) idx.2 := by
          change 1 * R (CovariantSobolev.jetAt Adj g DA.val W 1 q
            (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
          exact (one_mul _).trans (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
            R (CovariantSobolev.jetAt Adj g DA.val W 1 q vs) idx.2) he)
        have hNative : d (c • cR) = c • d cR ∧ d (T + c • cR) = d T + c • d cR :=
          native_scalar_first_jet_add_smul E Eadj g Ac DA T cR hT hcR c q v
        have hCoeff (z : AdjV q) : R (c • z) idx.2 = c * R z idx.2 :=
          congrArg (fun y => y idx.2) (map_smul R c z)
      · change J (c • cR) q idx = c * J cR q idx
        calc
          _ = R (d (c • cR)) idx.2 := hValue _
          _ = R (c • d cR) idx.2 := congrArg (fun z : AdjV q => R z idx.2) hNative.1
          _ = c * R (d cR) idx.2 := hCoeff _
          _ = _ := congrArg (c * ·) (hValue cR).symm
      · change J (T + c • cR) q idx = J T q idx + c * J cR q idx
        calc
          _ = R (d (T + c • cR)) idx.2 := hValue _
          _ = R (d T + c • d cR) idx.2 := congrArg (fun z : AdjV q => R z idx.2) hNative.2
          _ = R (d T) idx.2 + R (c • d cR) idx.2 :=
            congrArg (fun y => y idx.2) (map_add R (d T) (c • d cR))
          _ = R (d T) idx.2 + c * R (d cR) idx.2 := congrArg (_ + ·) (hCoeff _)
          _ = _ := congrArg₂ (fun a b => a + c * b) (hValue T).symm (hValue cR).symm
    exact ⟨(congrArg iso hj.1).trans (map_smul iso _ _),
      (congrArg iso hj.2).trans (by rw [map_add, map_smul])⟩
  have hReadR (c : ℝ) : (fun q : P => dR c q) =ᵐ[μ] grad (c • cR) := by
    change (fun q : P => (c • yR) q) =ᵐ[μ] grad (c • cR)
    filter_upwards [Lp.coeFn_smul c yR, hGradL2.coeFn_toLp] with q hs hy
    change (c • yR) q = c • yR q at hs
    exact hs.trans ((congrArg (c • ·) hy).trans (hGradLinear cR hcR c q).1.symm)
  run_tac liftM (recordBoundary "SAME_SCALAR_CORE_GRADIENT_AND_CARTAN_CLMS")
  refine ⟨dX,dR,dA,hReadDA,hReadX,hReadR,?_⟩
  intro t c
  let T : Tensor 0 := fun q => φ q • t.val.val q
  have hT : CovariantSobolev.SmoothTensor Adj T :=
    original_smooth_scalar_mul_tensor E Eadj φ hφ 0 t.val.val t.val.property.1
  have hD : dA (WithLp.toLp 2 (liftCore t,c)) = dX (liftCore t) + dR c := rfl
  rw [hD]
  filter_upwards [Lp.coeFn_add (dX (liftCore t)) (dR c),hReadX t,hReadR c] with q ha hx hr
  change (dX (liftCore t) + dR c) q = dX (liftCore t) q + dR c q at ha
  exact ha.trans ((congrArg₂ (· + ·) hx (hr.trans (hGradLinear cR hcR c q).1)).trans
    (hGradLinear T hT c q).2.symm)


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient
