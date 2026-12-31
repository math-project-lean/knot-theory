import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPerturbationActsOnTheCartanColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarLaplacianHasItsActualCartanColumn

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1027:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dd5c73053e3a_B1027_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

private theorem smooth_scalar_tensor_add_sub
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T U : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T + U) ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T - U) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro T U hT hU
  refine ⟨?_,?_⟩
  · intro q idx
    refine ((hT q idx).add (hU q idx)).congr ?_
    intro z hz
    let p := (extChartAt (𝓡 4) q).symm z
    let args := fun j : Fin 0 => chartFrame q z (idx j)
    let e := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ p hz.2
    exact map_add e (T p args) (U p args)
  · intro q idx
    refine ((hT q idx).sub (hU q idx)).congr ?_
    intro z hz
    let p := (extChartAt (𝓡 4) q).symm z
    let args := fun j : Fin 0 => chartFrame q z (idx j)
    let e := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ p hz.2
    exact map_sub e (T p args) (U p args)

private theorem native_delta_add_smul_at
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T U : ASDAdjoint.CovariantTensor E 0) (a : ℝ),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ q : ASDGeometry.Complement G,
      scalarNativeDeltaCore E J g A D (T + a • U) q 0 =
        scalarNativeDeltaCore E J g A D T q 0 + a • scalarNativeDeltaCore E J g A D U q 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g A D T U a hT hU q
  have hU' : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (a • U) :=
    original_smooth_scalar_mul_tensor E J (fun _ => a) contMDiff_const 0 U hU
  have hM := (smooth_scalar_tensor_add_sub E J T (a • U) hT hU').1
  have hApply (σ τ : ASDAdjoint.Section E) (hσ : ASDAdjoint.SmoothSection E J σ)
      (hτ : ASDAdjoint.SmoothSection E J τ) (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
      D.val (σ + a • τ) p v = D.val σ p v + a • D.val τ p v := by
    have hc : ASDAdjoint.SmoothSection E J (a • τ) :=
      (contMDiff_const : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : ASDGeometry.Complement G => a)).smul_section hτ
    have hAdd := D.val.isCovariantDerivativeOnUniv.add (x := p)
      ((hσ p).mdifferentiableAt (by simp)) ((hc p).mdifferentiableAt (by simp))
    have hSmul := D.val.isCovariantDerivativeOnUniv.smul_const a
      ((hτ p).mdifferentiableAt (by simp))
    rw [hSmul] at hAdd
    exact DFunLike.congr_fun hAdd v
  have hJet (v w : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (T + a • U) 2 q ![v,w] =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 q ![v,w] +
          a • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 q ![v,w] := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    obtain ⟨Y,hY,hYq⟩ := original_global_smooth_vector_field_with_value q w
    rw [← hXq, ← hYq,
      original_adjoint_scalar_second_jet_native_value E J g A D _ hM X Y hX hY,
      original_adjoint_scalar_second_jet_native_value E J g A D T hT X Y hX hY,
      original_adjoint_scalar_second_jet_native_value E J g A D U hU X Y hX hY]
    let σ : ASDAdjoint.Section E := fun p => T p 0
    let τ : ASDAdjoint.Section E := fun p => U p 0
    let σY : ASDAdjoint.Section E := fun p => D.val σ p (Y p)
    let τY : ASDAdjoint.Section E := fun p => D.val τ p (Y p)
    have hσ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hτ := original_smooth_scalar_tensor_has_smooth_native_section E J U hU
    have hσY := original_native_scalar_covariant_directional_section_smooth E J g A D T hT Y hY
    have hτY := original_native_scalar_covariant_directional_section_smooth E J g A D U hU Y hY
    have hDir : (fun p => D.val (σ + a • τ) p (Y p)) = σY + a • τY := by
      funext p
      exact hApply σ τ hσ hτ p (Y p)
    let vLC := CovariantSobolev.leviCivitaFormula g Y X q
    change D.val (fun p => D.val (σ + a • τ) p (Y p)) q (X q) - D.val (σ + a • τ) q vLC =
      (D.val σY q (X q) - D.val σ q vLC) + a • (D.val τY q (X q) - D.val τ q vLC)
    rw [hDir, hApply σY τY hσY hτY q (X q), hApply σ τ hσ hτ q vLC, smul_sub]
    abel
  have hTrace (V : ASDAdjoint.CovariantTensor E 0) (hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V) :
      scalarNativeDeltaCore E J g A D V q 0 =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val V 2 q
          ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val V 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g A D V hV q).symm
  rw [hTrace _ hM, hTrace _ hT, hTrace _ hU]
  simp_rw [hJet]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, neg_add, smul_neg]

run_cmd recordBoundary "LITERAL_NATIVE_DELTA_LINEARITY_DECL_DONE"

theorem same_original_Cartan_cutoff_extends_the_actual_scalar_laplacian :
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
            ∀ᵐ q ∂μ, readY (L x) q 0 = ΔA (readD x) q 0) := by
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
  let J := S.adjoint
  let φ := S.weight
  have hNe (q : P) : φ q ≠ 0 := (hW.1.2.1 q).1.ne'
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  obtain ⟨χR,hχ,hSupp,hχTime,hCartan⟩ :=
    OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm.same_original_cartan_time_cutoff_has_its_actual_reference_laplacian_and_bounds
      S hGeom hW hFrames region r hOpen hDisj hRegion hTime
  have hχOff (p : P) (hp : p ∉ region false) : χR p = 0 :=
    notMem_support.mp (fun h => hp (hSupp (subset_tsupport _ h)))
  have hχBound (p : P) : 0 ≤ χR p ∧ χR p ≤ 1 := by
    by_cases hp : p ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false p).mp hp
      rw [hχTime z hz ht]
      exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    · rw [hχOff p hp]
      exact ⟨le_rfl,zero_le_one⟩
  have hχPlateau (p : P) (hp : p ∈ region false) (hr : 3 ≤ r false p) : χR p = 1 := by
    obtain ⟨z,hz,ht,rfl⟩ := (hRegion false p).mp hp
    rw [hTime false z hz ht] at hr
    rw [hχTime z hz ht]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨χR,hχ,hSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨hcR,hInf₀,hInf₁,_,_,hRef⟩ := hCartan ζ hζ hPar hUnit
  run_tac liftM (recordBoundary "SAME_B1017_CARTAN_AND_REFERENCE_COLUMN")
  have hPert :=
    OriginalASDScalarPerturbationActsOnTheCartanColumn.same_original_relative_scalar_laplacian_maps_bounded_reference_jets_into_the_weighted_target
      S hGeom hFlat hW hFrames hLift region hOpen hRegion A aRef aH hAReal hAWeighted
      Aactual hAc DA model cR hcR hInf₀ hInf₁
  run_tac liftM (recordBoundary "SAME_B1014_PERTURBATION_COLUMN")
  let rank := ASDDomains.coefficientDimension
  let V := CovariantSobolev.JetValue (n := 4) (r := rank) 0 0
  let coef (w : P → ℝ) (T : Tensor 0) : P → V := CovariantWeakSobolev.weightedTensor Adj g b w T
  let invWeight := fun q : P => (φ q)⁻¹
  have hZeroValue (w : P → ℝ) (T : Tensor 0) (q : P) :
      coef w T q = WithLp.toLp 2 (fun idx : CovariantSobolev.JetIndex (n := 4) (r := rank) 0 0 =>
        w q * (CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b (T q 0)) idx.2) := by
    apply PiLp.ext
    intro idx
    have h := show (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) from Subsingleton.elim _ _
    change w q * CovariantSobolev.metricFiberCoefficient Adj b q
      (T q (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
    rw [h]
    rfl
  have hCoefAdd (w : P → ℝ) (T U : Tensor 0) : coef w T + coef w U = coef w (T + U) := by
    funext q
    change coef w T q + coef w U q = coef w (T+U) q
    rw [hZeroValue,hZeroValue,hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change w q * R (T q 0) idx.2 + w q * R (U q 0) idx.2 = w q * R (T q 0 + U q 0) idx.2
    rw [R.map_add]
    change _ = w q * (R (T q 0) idx.2 + R (U q 0) idx.2)
    exact (mul_add _ _ _).symm
  let nativeColumn := ΔA cR
  have hNative : MemLp (coef invWeight nativeColumn) 2 μ := by
    have hm : MemLp (coef invWeight (ΔA cR - Δref cR) + coef invWeight (Δref cR)) 2 μ :=
      hPert.add hRef
    rwa [hCoefAdd, sub_add_cancel] at hm
  have hColumnSmooth : CovariantSobolev.SmoothTensor Adj nativeColumn :=
    original_scalar_native_delta_core_smooth E J g Ac DA cR hcR
  let column := fun q : P => invWeight q • nativeColumn q
  have hColumn : CovariantSobolev.SmoothTensor Adj column :=
    original_smooth_scalar_mul_tensor E J invWeight (hφ.inv₀ hNe) 0 nativeColumn hColumnSmooth
  let zeroRead := CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) column 0
  have hNormalizedRead : zeroRead = coef invWeight nativeColumn := by
    funext q
    have h := congrFun (original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref column) q
    change zeroRead q = coef (fun _ => 1) column q at h
    rw [h,hZeroValue,hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change 1 * (R ((φ q)⁻¹ • nativeColumn q 0)) idx.2 = (φ q)⁻¹ * (R (nativeColumn q 0)) idx.2
    rw [one_mul, R.map_smul]
    rfl
  have hL₂ : MemLp zeroRead 2 μ := by
    rw [hNormalizedRead]
    exact hNative
  obtain ⟨u₀,_,_,_,hu₀,_,_,_⟩ :=
    OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget.the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure
      S column hColumn hL₂
  run_tac liftM (recordBoundary "EXACT_NORMALIZED_COLUMN_IN_SAME_B1001_TARGET")
  let y₀ := encY.symm u₀
  have hY₀ : ∀ᵐ q ∂μ, readY y₀ q 0 = nativeColumn q 0 := by
    have hy := hPhysY y₀
    change coef (fun _ => 1) (readY y₀) =ᵐ[μ] (fun q => φ q •
      (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 (encY y₀)) q) at hy
    have hEnc : encY y₀ = u₀ := encY.apply_symm_apply _
    rw [hEnc] at hy
    filter_upwards [hy,hL₂.coeFn_toLp] with q hyq hq
    change coef (fun _ => 1) (readY y₀) q = φ q • ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 u₀ q at hyq
    change ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 u₀ = hL₂.toLp zeroRead at hu₀
    change (hL₂.toLp zeroRead) q = zeroRead q at hq
    rw [hu₀,hq,hNormalizedRead,hZeroValue,hZeroValue] at hyq
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    apply R.injective
    apply PiLp.ext
    intro j
    have h := congrArg (fun v : V => v (0,j)) hyq
    change 1 * R (readY y₀ q 0) j = φ q * ((φ q)⁻¹ * R (nativeColumn q 0) j) at h
    rwa [one_mul, ← mul_assoc,mul_inv_cancel₀ (hNe q),one_mul] at h
  run_tac liftM (recordBoundary "ACTUAL_PHYSICAL_CARTAN_TARGET_READ")
  have hYZero : readY (0 : Y) = 0 := by
    have h : readY (0 : Y) = readY 0 + readY 0 := by
      simpa only [smul_zero,add_zero,one_smul] using hLinearY (0 : Y) 0 1
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hYSmul (a : ℝ) (y : Y) : readY (a • y) = a • readY y := by
    simpa only [zero_add,hYZero] using hLinearY (0 : Y) y a
  have hSmoothZero : CovariantSobolev.SmoothTensor Adj (0 : Tensor 0) :=
    CovariantSobolev.SmoothTensor_zero Adj 0
  have hDeltaZero (q : P) : ΔA (0 : Tensor 0) q 0 = 0 := by
    have h := native_delta_add_smul_at E J g Ac DA (0 : Tensor 0) 0 1 hSmoothZero hSmoothZero q
    change ΔA ((0 : Tensor 0) + (1 : ℝ) • 0) q 0 = ΔA 0 q 0 + (1 : ℝ) • ΔA 0 q 0 at h
    simp only [one_smul,add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hDeltaSmul (a : ℝ) (q : P) : ΔA (a • cR) q 0 = a • nativeColumn q 0 := by
    have h := native_delta_add_smul_at E J g Ac DA 0 cR a hSmoothZero hcR q
    change ΔA (0 + a • cR) q 0 = ΔA 0 q 0 + a • nativeColumn q 0 at h
    simpa only [zero_add,hDeltaZero] using h
  let gR : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight y₀
  have hColValue (a : ℝ) : ∀ᵐ q ∂μ, readY (gR a) q 0 = ΔA (a • cR) q 0 := by
    have hG : readY (gR a) = a • readY y₀ := hYSmul a y₀
    filter_upwards [hY₀] with q hq
    rw [hG, hDeltaSmul]
    change a • readY y₀ q 0 = a • nativeColumn q 0
    rw [hq]
  obtain ⟨L₀,Lref,Pert,hDecomp,hValues⟩ :=
    OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator.same_original_DA_is_the_actual_low_weighted_scalar_operator
      S hGeom hFlat hW hFrames hLift region hOpen hRegion A aRef aH hAReal hAWeighted
      Aactual hAc DA model X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY
  run_tac liftM (recordBoundary "SAME_B1006_LOW_OPERATOR_AND_CARTAN_COLUMN")
  let L : D →L[ℝ] Y := L₀.comp (WithLp.fstL 2 ℝ X ℝ) + gR.comp (WithLp.sndL 2 ℝ X ℝ)
  have hL (x : D) : L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2 := rfl
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hNative,hDecomp,hValues,hL,hColValue,?_⟩
  intro x hx
  let u := (WithLp.ofLp x).1
  let a := (WithLp.ofLp x).2
  have hs : CovariantSobolev.SmoothTensor Adj (a • cR) :=
    original_smooth_scalar_mul_tensor E J (fun _ => a) contMDiff_const 0 cR hcR
  have he : readD x - a • cR = readX u := by
    change readX u + a • cR - a • cR = readX u
    exact add_sub_cancel_right _ _
  have hIn : CovariantSobolev.SmoothTensor Adj (readX u) :=
    he ▸ (smooth_scalar_tensor_add_sub E J (readD x) (a • cR) hx hs).2
  have hRead : readY (L x) = readY (L₀ u) + readY (gR a) := by
    rw [hL]
    simpa only [one_smul] using hLinearY (L₀ u) (gR a) 1
  filter_upwards [hValues u hIn,hColValue a] with q hq hqR
  rw [hRead]
  change readY (L₀ u) q 0 + readY (gR a) q 0 = ΔA (readD x) q 0
  rw [hq.2.2, hqR, hDeltaSmul a q]
  exact (native_delta_add_smul_at E J g Ac DA (readX u) cR a hIn hcR q).symm

run_cmd recordBoundary "ACTUAL_EXTENDED_SCALAR_GRAPH_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarLaplacianHasItsActualCartanColumn
