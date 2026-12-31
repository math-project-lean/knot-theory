import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient

universe u v


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1370:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1b903df46d80_B1370_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    ∀ (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (encX : X ≃ₜ W 0 2) (readX : X → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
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
      ∀ (χR : P → ℝ),
        (∀ q ∉ region false, χR q = 0) →
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          χR (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) →
      let cR : Tensor 0 := fun p => χR p • ζ p;
      let rA := ASDDomains.coefficientDimension;
      let GradF := EuclideanSpace ℝ (Fin (4 * rA));
      let Mid := Lp GradF 2 μ;
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
      let GradJ := fun (z : Tensor 0) =>
        CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) z (1 : ℕ);
      let grad := fun (z : Tensor 0) (q : P) =>
        KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry rA (GradJ z q);
      let liftCore := fun (a : Core) => encX.symm
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a);
      let slab := {q : P | q ∈ region false ∧ r false q ∈ Set.Icc (2 : ℝ) 3};
      CovariantSobolev.SmoothTensor Adj cR ∧
      (∀ q ∉ slab, GradJ cR q = 0) ∧ MemLp (GradJ cR) 2 μ ∧ MemLp (GradJ cR) ∞ μ ∧
      ∃ (dX : X →L[ℝ] Mid) (dR : ℝ →L[ℝ] Mid) (dRefExt : D →L[ℝ] Mid),
        (∀ x : D, dRefExt x = dX (WithLp.ofLp x).1 + dR (WithLp.ofLp x).2) ∧
        (∀ t : Core, (fun q : P => dX (liftCore t) q) =ᵐ[μ]
          grad (fun q => S.weight q • t.val.val q)) ∧
        (∀ c : ℝ, (fun q : P => dR c q) =ᵐ[μ] grad (c • cR)) ∧
        (∀ (t : Core) (c : ℝ), (fun q : P => dRefExt (WithLp.toLp 2 (liftCore t,c)) q) =ᵐ[μ]
          grad ((fun q => S.weight q • t.val.val q) + c • cR))


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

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


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_reference_extended_scalar_graph_supplies_its_native_covariant_gradient : literalOriginalJudgment.{u,v} := by
  classical
  intro K disk ν omega S hGeom _hFlat hW P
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
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime Aref Dref
    X _ _ _ encX readX hPhysX hLinearX ζ hζ hPar hUnit μ b D χR hχOff hχTime
    cR rA GradF Mid Core GradJ grad liftCore slab
  let E := S.bundle
  let Eadj := S.adjoint
  let φ := S.weight
  let := S.completion.ambientT2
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
  have hRefOff (q : P) (hq : q ∉ slab) : GradJ cR q = 0 := by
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
  have hCartanData : CovariantSobolev.SmoothTensor Adj cR ∧ MemLp (GradJ cR) ∞ μ := by
    have hRead := hCartan ζ hζ hPar hUnit
    change CovariantSobolev.SmoothTensor Adj (fun q => χ q • ζ q) ∧
      MemLp (CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1)
        (fun q => χ q • ζ q) 0) ∞ μ ∧
      MemLp (GradJ (fun q => χ q • ζ q)) ∞ μ ∧ _ at hRead
    rw [hχEq] at hRead
    exact ⟨hRead.1,hRead.2.2.1⟩
  obtain ⟨hcR,hT1Inf⟩ := hCartanData
  have hT1L2 : MemLp (GradJ cR) 2 μ :=
    hT1Inf.mono_exponent_of_measure_support_ne_top hRefOff hSlabFin.ne le_top
  run_tac liftM (recordBoundary "SAME_FIRST_REFERENCE_CARTAN_JET_ON_FINITE_PHYSICAL_SLAB")

  refine ⟨hcR,hRefOff,hT1L2,hT1Inf,?_⟩
  obtain ⟨N,hN⟩ := same_original_raw_supplies_bounded_reference_weighted_gradient
    S hGeom hW (fun a => (hFrames a).2.2.2) hLift region hOpen hRegion
    X encX readX hPhysX hLinearX
  run_tac liftM (recordBoundary "SAME_ORIGINAL_REFERENCE_GRADIENT_ON_THE_EXACT_CORE")
  obtain ⟨dX,hdX⟩ := original_scalar_gradient_CLM_has_actual_final_Mid_values μ rA N
  let iso := originalScalarGradientCoefficientIsometry rA
  let gradL := iso.toContinuousLinearEquiv.toContinuousLinearMap
  have hReadX (t : Core) : (fun q : P => dX (liftCore t) q) =ᵐ[μ]
      grad (fun q => φ q • t.val.val q) := by
    filter_upwards [hdX (liftCore t), hN t] with q hd hn
    exact hd.trans (congrArg iso hn)
  have hGradL2 : MemLp (grad cR) 2 μ := gradL.comp_memLp' hT1L2
  let yR : Mid := hGradL2.toLp (grad cR)
  let dR : ℝ →L[ℝ] Mid := (ContinuousLinearMap.id ℝ ℝ).smulRight yR
  let dRefExt : D →L[ℝ] Mid := dX.comp (WithLp.fstL 2 ℝ X ℝ) + dR.comp (WithLp.sndL 2 ℝ X ℝ)
  have hReadDA (x : D) : dRefExt x = dX (WithLp.ofLp x).1 + dR (WithLp.ofLp x).2 := rfl
  have hGradLinear (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T) (c : ℝ)
      (q : P) : grad (c • cR) q = c • grad cR q ∧
        grad (T + c • cR) q = grad T q + c • grad cR q := by
    have hj : GradJ (c • cR) q = c • GradJ cR q ∧
        GradJ (T + c • cR) q = GradJ T q + c • GradJ cR q := by
      constructor <;> (apply PiLp.ext; intro idx; change (Fin 1 → Fin 4) × Fin rA at idx)
      all_goals
        let v := CovariantSobolev.metricFrame g q (idx.1 0)
        have he : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (idx.1 j)) = fun _ => v :=
          funext fun j => congrArg (fun k => CovariantSobolev.metricFrame g q (idx.1 k))
            (Subsingleton.elim j 0)
        let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
        let d (W : Tensor 0) : AdjV q :=
          CovariantSobolev.jetAt Adj g Dref.val W 1 q (fun _ => v)
        have hValue (W : Tensor 0) : GradJ W q idx = R (d W) idx.2 := by
          change 1 * R (CovariantSobolev.jetAt Adj g Dref.val W 1 q
            (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
          exact (one_mul _).trans (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
            R (CovariantSobolev.jetAt Adj g Dref.val W 1 q vs) idx.2) he)
        have hNative : d (c • cR) = c • d cR ∧ d (T + c • cR) = d T + c • d cR :=
          native_scalar_first_jet_add_smul E Eadj g Aref Dref T cR hT hcR c q v
        have hCoeff (z : AdjV q) : R (c • z) idx.2 = c * R z idx.2 :=
          congrArg (fun y => y idx.2) (map_smul R c z)
      · change GradJ (c • cR) q idx = c * GradJ cR q idx
        calc
          _ = R (d (c • cR)) idx.2 := hValue _
          _ = R (c • d cR) idx.2 := congrArg (fun z : AdjV q => R z idx.2) hNative.1
          _ = c * R (d cR) idx.2 := hCoeff _
          _ = _ := congrArg (c * ·) (hValue cR).symm
      · change GradJ (T + c • cR) q idx = GradJ T q idx + c * GradJ cR q idx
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
  refine ⟨dX,dR,dRefExt,hReadDA,hReadX,hReadR,?_⟩
  intro t c
  let T : Tensor 0 := fun q => φ q • t.val.val q
  have hT : CovariantSobolev.SmoothTensor Adj T :=
    original_smooth_scalar_mul_tensor E Eadj φ hW.1.1 0 t.val.val t.val.property.1
  have hD : dRefExt (WithLp.toLp 2 (liftCore t,c)) = dX (liftCore t) + dR c := rfl
  rw [hD]
  filter_upwards [Lp.coeFn_add (dX (liftCore t)) (dR c),hReadX t,hReadR c] with q ha hx hr
  change (dX (liftCore t) + dR c) q = dX (liftCore t) q + dR c q at ha
  exact ha.trans ((congrArg₂ (· + ·) hx (hr.trans (hGradLinear cR hcR c q).1)).trans
    (hGradLinear T hT c q).2.symm)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_reference_extended_scalar_graph_supplies_its_native_covariant_gradient

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient
