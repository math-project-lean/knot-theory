import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1056:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3f87174bcf72_B1056_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem memLp_bounded_real_smul
    {P V : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : P → ℝ} {c : ℝ} {f : P → V} (hφ : AEStronglyMeasurable φ μ)
    (hle : ∀ q, ‖φ q‖ ≤ c) (hf : MemLp f 2 μ) :
    MemLp (fun q => φ q • f q) 2 μ := by
  apply hf.of_le_mul (c := c) (hφ.smul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun q => by
    change ‖φ q • f q‖ ≤ c * ‖f q‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hle q) (norm_nonneg _)

private theorem memLp_euclidean_coordinates
    {P I : Type*} [MeasurableSpace P] [Fintype I] {μ : Measure P}
    {f : I → P → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun p => (WithLp.toLp 2 fun i : I => f i p : EuclideanSpace ℝ I)) 2 μ := by
  classical
  let v := fun (i : I) (a : ℝ) => PiLp.single (β := fun _ : I => ℝ) 2 i a
  have hi (i : I) : Isometry (v i) :=
    Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2 (fun _ : I => ℝ) i a b
  have hv (i : I) : MemLp (v i ∘ f i) 2 μ :=
    (hi i).lipschitzWith.comp_memLp (by simp [v]) (hf i)
  have hs := memLp_finsetSum Finset.univ (f := fun i => v i ∘ f i) (fun i _ => hv i)
  convert hs using 1
  funext p
  apply PiLp.ext
  intro i
  let read : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : I => ℝ) i
  change f i p = read (∑ j, v j (f j p))
  rw [map_sum]
  simp [read, v, PiLp.proj, PiLp.single_apply]

private theorem memLp_of_zero_off {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] {μ : Measure P} {s : Set P} {f : P → V}
    (hs : MeasurableSet s) (hf : MemLp f 2 (μ.restrict s))
    (hzero : ∀ p ∉ s, f p = 0) : MemLp f 2 μ := by
  have h := (memLp_indicator_iff_restrict hs).mpr hf
  refine h.ae_eq (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ s
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp, hzero p hp]

run_cmd recordBoundary "LOCAL_L2_HELPERS_CHECKED"

set_option linter.style.haveILetI false in
private theorem actual_scalar_zero_and_first_jet_coordinates
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G),
      let ad := ASDAdjoint.AdjointModel
      let b := ASDDomains.coefficientBasis
      let r := ASDDomains.coefficientDimension
      let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
      (CovariantSobolev.weightedJet ad g D b (fun _ => 1) T 0 q =
        WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => R (T q 0) i.2)) ∧
      (∀ i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1,
        CovariantSobolev.weightedJet ad g D b (fun _ => 1) T 1 q i =
          R (D (fun p => T p 0) q (CovariantSobolev.metricFrame g q (i.1 ⟨0,by decide⟩))) i.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro g D T q
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  refine ⟨?_,?_⟩
  · apply PiLp.ext
    intro i
    let v : Fin (CovariantSobolev.tensorRank 0 0) → TangentSpace (𝓡 4) q :=
      fun j => CovariantSobolev.metricFrame g q (i.1 j)
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g D T 0 q v) i.2 = R (T q 0) i.2
    rw [one_mul]
    have hv : CovariantSobolev.jetAt ad g D T 0 q v = T q 0 := by
      unfold CovariantSobolev.jetAt
      change T q (fun j => FiberBundle.extend (Model 4) (v j) q) = T q 0
      exact congrArg (T q) (Subsingleton.elim _ _)
    exact congrArg (fun x => R x i.2) hv
  · intro i
    let j₀ : Fin (CovariantSobolev.tensorRank 0 1) := ⟨0,by decide⟩
    let v := CovariantSobolev.metricFrame g q (i.1 j₀)
    let slots : Fin (CovariantSobolev.tensorRank 0 1) → TangentSpace (𝓡 4) q :=
      fun j => CovariantSobolev.metricFrame g q (i.1 j)
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g D T 1 q slots) i.2 =
      R (D (fun p => T p 0) q v) i.2
    rw [one_mul]
    have he : slots = fun _ => v := by
      funext j
      exact congrArg (fun h => CovariantSobolev.metricFrame g q (i.1 h))
        (Subsingleton.elim (show Fin 1 from j) (show Fin 1 from j₀))
    have hv := (congrArg (CovariantSobolev.jetAt ad g D T 1 q) he).trans
      (original_adjoint_scalar_first_native_jet_value E J g D T q v)
    exact congrArg (fun x => R x i.2) hv

set_option linter.style.haveILetI false in
private theorem actual_first_jet_zero_on_zero_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ q : ASDGeometry.Complement G, (∀ᶠ p in 𝓝 q, T p 0 = 0) →
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) T 1 q = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D T hT q hGerm
  have hS := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hd := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hS q).mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection _ _)
    (Filter.univ_mem : (Set.univ : Set (ASDGeometry.Complement G)) ∈ 𝓝 q) hGerm
  have hD : D.val (fun p => T p 0) q = 0 := hd.trans D.val.isCovariantDerivativeOnUniv.zero
  apply PiLp.ext
  intro i
  have hi := (actual_scalar_zero_and_first_jet_coordinates E J g D.val T q).2 i
  rw [hD,zero_apply,map_zero] at hi
  exact hi

private theorem same_smooth_scalar_square_differential
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (χ : P → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ) (q : P) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun p => (χ p)^2) q v = 2 * χ q * mvfderiv (𝓡 4) χ q v := by
  have hF : (fun p => (χ p)^2) = χ*χ := funext fun p => pow_two (χ p)
  rw [hF,mvfderiv_mul (hχ.mdifferentiableAt (x := q) (by simp)) (hχ.mdifferentiableAt (x := q) (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

run_cmd recordBoundary "ACTUAL_ZERO_AND_FIRST_CFC_GERM_AND_SCALAR_SQUARE_DECL_DONE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_ambient_scalar_cutoff_squared_is_an_original_compact_full_axis_test :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let ambient := fun p : P => (p.val : Completion.Ambient disk);
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    ∀ (χA : Completion.Ambient disk → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA → HasCompactSupport χA →
      (∀ s : Completion.Surface disk,
        ContDiffOn ℝ ∞
          (χA ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart)
          (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) →
      let χ : P → ℝ := fun q => χA (ambient q);
      let K := tsupport χA;
      let μK := μ.restrict (ambient ⁻¹' K);
      let dχ := fun (i : Fin 4) (q : P) =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i);
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      (∀ i, AEStronglyMeasurable (dχ i) μK) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ i q, |dχ i q| ≤ B) →
      ∀ T : ASDAdjoint.CovariantTensor E 0,
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
        MemLp (zero T) 2 μK → MemLp (grad T) 2 μK →
        ∃ W : Core, W.val.val = (fun q => (χ q)^2 • T q) ∧
          IsCompact (closure (ambient '' {q : P | W.val.val q 0 ≠ 0})) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  dsimp only
  intro A DA χA hχA hComp hPull hχBound hdMeas hB T hT hTOrb hZeroK hGradK
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1
  let ad := ASDAdjoint.AdjointModel
  let β := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry r
  let ambient : P → Completion.Ambient disk := fun p => p.val
  let χ := χA ∘ ambient
  let χ₂ : P → ℝ := fun p => (χ p)^2
  let support := ambient ⁻¹' tsupport χA
  let μK := μ.restrict support
  let dχ := fun (i : Fin 4) (q : P) =>
    mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i)
  let zero := fun (V : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 0
  let first := fun (V : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 1
  let grad := fun (V : ASDAdjoint.CovariantTensor E 0) (p : P) => iso (first V p)
  let U : ASDAdjoint.CovariantTensor E 0 := fun p => χ₂ p • T p
  have hInclusion : ContMDiff (𝓡 4) (𝓡 4) ∞ ambient :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ := hχA.comp hInclusion
  have hχ₂ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ₂ := hχ.pow 2
  have hUS : CovariantSobolev.SmoothTensor ad U :=
    original_smooth_scalar_mul_tensor E J χ₂ hχ₂ 0 T hT
  have hχOrb : ASDDomains.OrbifoldScalar E S.atlas χ₂ := by
    intro s
    let C := S.atlas.charts s
    let f := χA ∘ ASDGeometry.uniformizingMap G ν C.chart
    refine ⟨fun z => (f z)^2, (hPull s).pow 2, ?_, ?_⟩
    · intro z
      rfl
    · intro k z hz
      change (χA (ASDGeometry.uniformizingMap G ν C.chart
        (ASDAdjoint.deckCoordinates ν k z)))^2 =
        (χA (ASDGeometry.uniformizingMap G ν C.chart z))^2
      rw [C.deck_base k z hz]
  have hUOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 U :=
    original_orbifold_scalar_mul_tensor E S.atlas χ₂ hχOrb 0 T hTOrb
  run_tac liftM (recordBoundary "ACTUAL_FULL_AXIS_CUTOFF_LIFT")
  change MemLp (zero T) 2 μK at hZeroK
  change MemLp (grad T) 2 μK at hGradK
  change ∀ i, AEStronglyMeasurable (dχ i) μK at hdMeas
  change ∃ B : ℝ, 0 ≤ B ∧ ∀ i q, |dχ i q| ≤ B at hB
  change ∀ q, 0 ≤ χ q ∧ χ q ≤ 1 at hχBound
  obtain ⟨B, _, hB⟩ := hB
  have hχMeas : AEStronglyMeasurable χ μK := hχ.continuous.aestronglyMeasurable
  have hχ₂Meas : AEStronglyMeasurable χ₂ μK := hχ₂.continuous.aestronglyMeasurable
  have hχ₂Bound (q : P) : ‖χ₂ q‖ ≤ 1 := by
    change |(χ q)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [(hχBound q).1, (hχBound q).2]
  have hZeroProduct (p : P) : zero U p = χ₂ p • zero T p :=
    original_zero_jet_variable_scalar_mul E J g A.val.val DA χ₂ 0 T p
  have hFirstK : MemLp (first T) 2 μK := by
    let invGrad := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hRead : invGrad ∘ grad T = first T :=
      funext fun p => iso.symm_apply_apply (first T p)
    exact hRead ▸ invGrad.comp_memLp' hGradK
  let I := CovariantSobolev.JetIndex (n := 4) (r := r) 0 1
  let I₀ := CovariantSobolev.JetIndex (n := 4) (r := r) 0 0
  let normalProduct := fun (i : I) (p : P) =>
    dχ (i.1 ⟨0,by decide⟩) p * zero T p ((fun j => Fin.elim0 j),i.2)
  let cut := fun p : P => WithLp.toLp 2 (fun i : I => normalProduct i p)
  have hCutK : MemLp cut 2 μK := by
    apply memLp_euclidean_coordinates
    intro i
    let read : EuclideanSpace ℝ I₀ →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : I₀ => ℝ) ((fun j => Fin.elim0 j),i.2)
    exact memLp_bounded_real_smul (hdMeas (i.1 ⟨0,by decide⟩))
      (fun p => hB (i.1 ⟨0,by decide⟩) p) (read.comp_memLp' hZeroK)
  have hSect := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hNative (p : P) (v : TangentSpace (𝓡 4) p) :
      DA.val (fun q => U q 0) p v =
        χ₂ p • DA.val (fun q => T q 0) p v +
          (2*χ p*mvfderiv (𝓡 4) χ p v) • T p 0 := by
    have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
      ((hSect p).mdifferentiableAt (by simp)) (hχ₂.mdifferentiableAt (x := p) (by simp))
    have hL := DFunLike.congr_fun hD v
    have hU0' : (fun q => U q 0) = χ₂ • (fun q => T q 0) := rfl
    rw [hU0']
    exact hL.trans (congrArg (fun a : ℝ => χ₂ p • DA.val (fun q => T q 0) p v + a • T p 0)
      (same_smooth_scalar_square_differential χ hχ p v))
  have hFirstProduct (p : P) :
      first U p = χ₂ p • first T p + (2*χ p) • cut p := by
    apply PiLp.ext
    intro i
    let v := CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)
    let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
    have hC := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val T p).1
    have hZ : zero T p ((fun j => Fin.elim0 j),i.2) = F (T p 0) i.2 :=
      congrArg (fun (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) =>
        a ((fun j => Fin.elim0 j),i.2)) hC
    have hT' := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val T p).2 i
    have hU' := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val U p).2 i
    have hP := congrArg (fun x => F x i.2) (hNative p v)
    change first T p i = F (DA.val (fun q => T q 0) p v) i.2 at hT'
    change first U p i = F (DA.val (fun q => U q 0) p v) i.2 at hU'
    rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hT',hU']
    have hk : cut p i = mvfderiv (𝓡 4) χ p v * F (T p 0) i.2 :=
      congrArg (fun a => mvfderiv (𝓡 4) χ p v * a) hZ
    rw [hk]
    simp only [map_smul,map_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hP ⊢
    exact hP.trans (by ring)
  have hZK : MemLp (zero U) 2 μK := by
    rw [show zero U = fun p => χ₂ p • zero T p from funext hZeroProduct]
    exact memLp_bounded_real_smul hχ₂Meas hχ₂Bound hZeroK
  have hDK : MemLp (first U) 2 μK := by
    rw [show first U = (fun p => χ₂ p • first T p + (2 * χ p) • cut p) from
      funext hFirstProduct]
    have hMeas : AEStronglyMeasurable (fun p => 2 * χ p) μK :=
      aestronglyMeasurable_const.mul hχMeas
    have hBound (p : P) : ‖2 * χ p‖ ≤ 2 := by
      change |2 * χ p| ≤ 2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (hχBound p).1]
      linarith [(hχBound p).2]
    exact (memLp_bounded_real_smul hχ₂Meas hχ₂Bound hFirstK).add
      (memLp_bounded_real_smul hMeas hBound hCutK)
  run_tac liftM (recordBoundary "ACTUAL_ZERO_AND_FIRST_JETS_L2_ON_COMPACT_SUPPORT")
  have hSupportClosed : IsClosed support := isClosed_closure.preimage continuous_subtype_val
  have hCutZero (q : P) (hq : q ∉ support) : χ q = 0 := by
    change χA (ambient q) = 0
    exact image_eq_zero_of_notMem_tsupport hq
  have hUZero (q : P) (hq : q ∉ support) : U q 0 = 0 := by
    change χ q ^ 2 • T q 0 = 0
    simp only [hCutZero q hq,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]
  have hZGlobal : MemLp (zero U) 2 μ := by
    apply memLp_of_zero_off hSupportClosed.measurableSet hZK
    intro q hq
    rw [hZeroProduct, show χ₂ q = 0 by simp [χ₂, hCutZero q hq], zero_smul]
  have hDGlobal : MemLp (first U) 2 μ := by
    apply memLp_of_zero_off hSupportClosed.measurableSet hDK
    intro q hq
    apply actual_first_jet_zero_on_zero_germ E J g A.val.val DA U hUS q
    filter_upwards [hSupportClosed.isOpen_compl.mem_nhds hq] with p hp
    exact hUZero p hp
  let W : Core := ⟨⟨U, ⟨hUS, fun i => by fin_cases i <;> assumption⟩⟩, hUOrb⟩
  refine ⟨W, rfl, ?_⟩
  change IsCompact (closure (ambient '' {q : P | U q 0 ≠ 0}))
  have hAmbient : ambient '' {q : P | U q 0 ≠ 0} ⊆ tsupport χA := by
    rintro _ ⟨q, hq, rfl⟩
    by_contra hn
    exact hq (hUZero q hn)
  exact hComp.of_isClosed_subset isClosed_closure (closure_minimal hAmbient isClosed_closure)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests
