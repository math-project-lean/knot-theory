import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1050:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dbff547c29c3_B1050_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem integrable_and_integral_of_zero_outside
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (s : Set P) (hs : MeasurableSet s)
    (f : P → ℝ) (hZero : ∀ p ∉ s, f p = 0) (hInt : Integrable f (μ.restrict s)) :
    Integrable f μ ∧ (∫ p, f p ∂μ) = ∫ p, f p ∂μ.restrict s := by
  classical
  have hEq : s.indicator f = f := by
    funext p
    by_cases hp : p ∈ s
    · exact Set.indicator_of_mem hp f
    · rw [Set.indicator_of_notMem hp,hZero p hp]
  have hi : Integrable (s.indicator f) μ := (integrable_indicator_iff hs).mpr hInt
  refine ⟨hEq ▸ hi,?_⟩
  calc
    _ = ∫ p, s.indicator f p ∂μ := congrArg (fun v : P → ℝ => ∫ p, v p ∂μ) hEq.symm
    _ = _ := integral_indicator hs

private theorem l2_inner_integral
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (μ : Measure P) (f g : P → F)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p => inner ℝ (f p) (g p)) μ ∧
      (∫ p, inner ℝ (f p) (g p) ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  have hEq : (fun p => inner ℝ ((hf.toLp f) p) ((hg.toLp g) p)) =ᵐ[μ]
      (fun p => inner ℝ (f p) (g p)) := by
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p hF hG
    rw [hF,hG]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr hEq,?_⟩
  exact (integral_congr_ae hEq).symm.trans (L2.inner_def _ _).symm

private theorem l2_same_values_restrict_convergence
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] (μ μ' : Measure P) (hle : μ' ≤ μ)
    (f : ℕ → P → F) (g : P → F) (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => ((hf n).mono_measure hle).toLp (f n)) atTop
      (𝓝 ((hg.mono_measure hle).toLp g)) := by
  have hdist := tendsto_iff_edist_tendsto_0.mp h
  apply tendsto_iff_edist_tendsto_0.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist (fun _ => zero_le)
  intro n
  dsimp only
  rw [Lp.edist_toLp_toLp,Lp.edist_toLp_toLp]
  exact eLpNorm_mono_measure _ hle

private theorem extend_continuous_real_pairings
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (μ : Measure P) (s : Set P) (hs : MeasurableSet s)
    (a : P → F) (ha : MemLp a 2 (μ.restrict s))
    (w : ℕ → P → F) (b : P → F) (hw : ∀ n, MemLp (w n) 2 μ) (hb : MemLp b 2 μ)
    (hLim : Tendsto (fun n => (hw n).toLp (w n)) atTop (𝓝 (hb.toLp b)))
    (hwz : ∀ n p, p ∉ s → w n p = 0) (hbz : ∀ p ∉ s, b p = 0) :
    Integrable (fun p => inner ℝ (a p) (b p)) μ ∧
      Tendsto (fun n => ∫ p, inner ℝ (a p) (w n p) ∂μ) atTop
        (𝓝 (∫ p, inner ℝ (a p) (b p) ∂μ)) := by
  let μ' := μ.restrict s
  let hw' (n : ℕ) := (hw n).mono_measure (Measure.restrict_le_self : μ' ≤ μ)
  let hb' := hb.mono_measure (Measure.restrict_le_self : μ' ≤ μ)
  obtain ⟨hIB,hB⟩ := l2_inner_integral μ' a b ha hb'
  obtain ⟨hGB,hBG⟩ := integrable_and_integral_of_zero_outside μ s hs
    (fun p => inner ℝ (a p) (b p)) (fun p hp => by rw [hbz p hp,inner_zero_right]) hIB
  have hW (n : ℕ) : (∫ p, inner ℝ (a p) (w n p) ∂μ) =
      inner ℝ (ha.toLp a) ((hw' n).toLp (w n)) := by
    obtain ⟨hI,hIVal⟩ := l2_inner_integral μ' a (w n) ha (hw' n)
    exact (integrable_and_integral_of_zero_outside μ s hs _
      (fun p hp => by rw [hwz n p hp,inner_zero_right]) hI).2.trans hIVal
  have hlim' := l2_same_values_restrict_convergence μ μ' Measure.restrict_le_self w b hw hb hLim
  have hlim'' : Tendsto (fun n => inner ℝ (ha.toLp a) ((hw' n).toLp (w n))) atTop
      (𝓝 (inner ℝ (ha.toLp a) (hb'.toLp b))) := tendsto_const_nhds.inner hlim'
  have hEnd : inner ℝ (ha.toLp a) (hb'.toLp b) =
      ∫ p, inner ℝ (a p) (b p) ∂μ := hB.symm.trans hBG.symm
  rw [hEnd] at hlim''
  exact ⟨hGB,hlim''.congr' (Eventually.of_forall fun n => (hW n).symm)⟩

private theorem duplicate_unique_slot_inner (r : ℕ) (v w : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => v i.2))
      (WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => w i.2)) = inner ℝ v w := by
  have hsub : Subsingleton (Fin 0 → Fin 4) := ⟨fun x y => funext fun i => Fin.elim0 i⟩
  let : Unique (Fin 0 → Fin 4) := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_unique]

run_cmd recordBoundary "RESTRICTED_ACTUAL_L2_LIMIT_AND_PAIRING_DECL_DONE"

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
theorem the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
    let Δ := scalarNativeDeltaCore E J g A.val.val DA;
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let ambient := fun p : P => (p.val : Completion.Ambient disk);
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    ∀ (T : ASDAdjoint.CovariantTensor E 0) (W : Core),
      CovariantSobolev.SmoothTensor ad T →
      let U := W.val.val;
      let K₀ := closure (ambient '' {p : P | U p 0 ≠ 0});
      IsCompact K₀ →
      let μK := μ.restrict (ambient ⁻¹' K₀);
      MemLp (zero (Δ T)) 2 μK → MemLp (grad T) 2 μK →
      let pairing := fun p : P => inner ℝ (Δ T p 0) (U p 0);
      let energy := fun p : P => inner ℝ (grad T p) (grad U p);
      Integrable pairing μ ∧ Integrable energy μ ∧
      (∫ p : P, pairing p ∂μ) = ∫ p : P, energy p ∂μ ∧
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
        (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) → U = (fun p => (χ p)^2 • T p) →
        let cut := fun p : P => iso (WithLp.toLp 2
          (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
            mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
              zero T p ((fun j => Fin.elim0 j), i.2)));
        let energyP := fun p : P => (χ p)^2 * ‖grad T p‖ ^ 2;
        let fluxP := fun p : P => χ p * inner ℝ (grad T p) (cut p);
        Integrable energyP μ ∧ Integrable fluxP μ ∧
        (∫ p : P, pairing p ∂μ) =
          (∫ p : P, energyP p ∂μ) + 2 * (∫ p : P, fluxP p ∂μ) ∧
        ((∀ᵐ p ∂μ, Δ T p 0 = 0) →
          (∫ p : P, energyP p ∂μ) = -2 * ∫ p : P, fluxP p ∂μ) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro hB hS A DA T W hT hK₀ hΔK hGradK
  let ad := ASDAdjoint.AdjointModel
  let β := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry r
  let U := W.val.val
  let Δ := scalarNativeDeltaCore E J g A.val.val DA
  let zero := fun (V : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 0
  let first := fun (V : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 1
  let grad := fun (V : ASDAdjoint.CovariantTensor E 0) (p : P) => iso (first V p)
  let ambient : P → X := fun p => p.val
  let K₀ := closure (ambient '' {p : P | U p 0 ≠ 0})
  let s := ambient ⁻¹' K₀
  let μK := μ.restrict s
  let pairing := fun p : P => inner ℝ (Δ T p 0) (U p 0)
  let energy := fun p : P => inner ℝ (grad T p) (grad U p)
  have hsC : IsClosed s := isClosed_closure.preimage continuous_subtype_val
  have hs : MeasurableSet s := hsC.measurableSet
  have hUS : CovariantSobolev.SmoothTensor ad U := W.val.property.1
  have hU0 (p : P) (hp : p ∉ s) : U p 0 = 0 := by
    by_contra h
    exact hp (subset_closure ⟨p,h,rfl⟩)
  obtain ⟨_,V,hV,_,hVlim⟩ :=
    OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation.the_same_original_compact_orbifold_scalar_core_is_a_limit_of_actual_deleted_axis_tests
      S hB hS A DA W hK₀
  let Vt (n : ℕ) := (V n).val.val
  have hVS (n : ℕ) : CovariantSobolev.SmoothTensor ad (Vt n) := (V n).val.property.1
  have hVC (n : ℕ) : IsCompact (closure {p : P | Vt n p 0 ≠ 0}) := (hV n).2.2.2.1
  have hV0 (n : ℕ) (p : P) (hp : p ∉ s) : Vt n p 0 = 0 := by
    by_contra h
    apply hp
    exact (hV n).2.2.2.2 (subset_closure ⟨p,h,rfl⟩)
  have hZSupport (V : ASDAdjoint.CovariantTensor E 0)
      (h : ∀ p ∉ s, V p 0 = 0) (p : P) (hp : p ∉ s) : zero V p = 0 := by
    have hRead := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val V p).1
    change zero V p = _ at hRead
    rw [hRead,h p hp]
    apply PiLp.ext
    intro i
    exact congrArg (fun x : EuclideanSpace ℝ (Fin r) => x i.2)
      (map_zero (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β))
  have hDSupport (V : ASDAdjoint.CovariantTensor E 0) (hVS : CovariantSobolev.SmoothTensor ad V)
      (h : ∀ p ∉ s, V p 0 = 0) (p : P) (hp : p ∉ s) : first V p = 0 := by
    apply actual_first_jet_zero_on_zero_germ E J g A.val.val DA V hVS p
    filter_upwards [hsC.isOpen_compl.mem_nhds hp] with q hq
    exact h q hq
  have hZeroInner (L R : ASDAdjoint.CovariantTensor E 0) (p : P) :
      inner ℝ (zero L p) (zero R p) = inner ℝ (L p 0) (R p 0) := by
    have hL := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val L p).1
    have hR := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val R p).1
    let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
    change zero L p = WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => F (L p 0) i.2) at hL
    change zero R p = WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => F (R p 0) i.2) at hR
    rw [hL,hR]
    exact (duplicate_unique_slot_inner r (F (L p 0)) (F (R p 0))).trans (F.inner_map_map _ _)
  have hFirstInner (L R : ASDAdjoint.CovariantTensor E 0) (p : P) :
      inner ℝ (first L p) (first R p) = inner ℝ (grad L p) (grad R p) :=
    (iso.inner_map_map _ _).symm
  have hWZ : MemLp (zero U) 2 μ := W.val.property.2 (0 : Fin 2)
  have hWD : MemLp (first U) 2 μ := W.val.property.2 (1 : Fin 2)
  have hVZ (n : ℕ) : MemLp (zero (Vt n)) 2 μ := (V n).val.property.2 (0 : Fin 2)
  have hVD (n : ℕ) : MemLp (first (Vt n)) 2 μ := (V n).val.property.2 (1 : Fin 2)
  have hZlim : Tendsto (fun n => (hVZ n).toLp (zero (Vt n))) atTop (𝓝 (hWZ.toLp (zero U))) :=
    (PiLp.continuous_apply (p := 2) (β := fun i : Fin 2 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 i.val) 2 μ) (0 : Fin 2)).continuousAt.tendsto.comp hVlim
  have hDlim : Tendsto (fun n => (hVD n).toLp (first (Vt n))) atTop (𝓝 (hWD.toLp (first U))) :=
    (PiLp.continuous_apply (p := 2) (β := fun i : Fin 2 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 i.val) 2 μ) (1 : Fin 2)).continuousAt.tendsto.comp hVlim
  let invGrad := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hGradRead : invGrad ∘ grad T = first T :=
    funext fun p => iso.symm_apply_apply (first T p)
  have hFirstK : MemLp (first T) 2 μK := hGradRead ▸ invGrad.comp_memLp' hGradK
  run_tac liftM (recordBoundary "SAME_B1043_NATIVE_ZERO_AND_GRADIENT_L2_APPROXIMANTS")
  obtain ⟨hpI,hpLim⟩ := extend_continuous_real_pairings μ s hs (zero (Δ T)) hΔK
    (fun n => zero (Vt n)) (zero U) hVZ hWZ hZlim (fun n => hZSupport _ (hV0 n)) (hZSupport _ hU0)
  obtain ⟨heI,heLim⟩ := extend_continuous_real_pairings μ s hs (first T) hFirstK
    (fun n => first (Vt n)) (first U) hVD hWD hDlim (fun n => hDSupport _ (hVS n) (hV0 n))
    (hDSupport _ hUS hU0)
  have hpI' : Integrable pairing μ := by simpa only [hZeroInner] using hpI
  have heI' : Integrable energy μ := by simpa only [hFirstInner] using heI
  have hGreenN (n : ℕ) :
      (∫ p : P, inner ℝ (zero (Δ T) p) (zero (Vt n) p) ∂μ) =
      ∫ p : P, inner ℝ (first T p) (first (Vt n) p) ∂μ := by
    simp only [hZeroInner,hFirstInner]
    exact (OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
      S hS A DA T (Vt n) hT (hVS n) (hVC n)).2.2
  have hGreen : (∫ p : P, pairing p ∂μ) = ∫ p : P, energy p ∂μ := by
    have heLim' := heLim.congr' (Eventually.of_forall fun n => (hGreenN n).symm)
    simpa only [hZeroInner,hFirstInner] using tendsto_nhds_unique hpLim heLim'
  refine ⟨hpI',heI',hGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_GREEN_EXTENDED_OVER_ACTUAL_AXIS")
  intro χ hχ hχBound hUeq
  let cut := fun p : P => iso (WithLp.toLp 2
    (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
      mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)) *
        zero T p ((fun j => Fin.elim0 j),i.2)))
  let energyP := fun p : P => (χ p)^2 * ‖grad T p‖^2
  let fluxP := fun p : P => χ p * inner ℝ (grad T p) (cut p)
  let χ₂ : P → ℝ := fun p => (χ p)^2
  have hχ₂ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ₂ := hχ.pow 2
  have hSect := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hNative (p : P) (v : TangentSpace (𝓡 4) p) :
      DA.val (fun q => U q 0) p v =
        χ₂ p • DA.val (fun q => T q 0) p v +
          (2*χ p*mvfderiv (𝓡 4) χ p v) • T p 0 := by
    have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
      ((hSect p).mdifferentiableAt (by simp)) (hχ₂.mdifferentiableAt (x := p) (by simp))
    have hL := DFunLike.congr_fun hD v
    have hU0' : (fun q => U q 0) = χ₂ • (fun q => T q 0) := by
      funext q
      exact congrArg (fun F : ASDAdjoint.CovariantTensor E 0 => F q 0) hUeq
    rw [hU0']
    exact hL.trans (congrArg (fun a : ℝ => χ₂ p • DA.val (fun q => T q 0) p v + a • T p 0)
      (same_smooth_scalar_square_differential χ hχ p v))
  have hGradProduct (p : P) :
      grad U p = χ₂ p • grad T p + (2*χ p) • cut p := by
    let k := WithLp.toLp 2 (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
      mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)) *
        zero T p ((fun j => Fin.elim0 j),i.2))
    have hProduct : first U p = χ₂ p • first T p + (2*χ p) • k := by
      apply PiLp.ext
      intro i
      let v := CovariantSobolev.metricFrame g p (i.1 ⟨0,by decide⟩)
      let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
      have hC := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val T p).1
      have hZ : zero T p ((fun j => Fin.elim0 j),i.2) = F (T p 0) i.2 := by
        exact congrArg (fun (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) =>
          a ((fun j => Fin.elim0 j),i.2)) hC
      have hT' := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val T p).2 i
      have hU' := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val U p).2 i
      have hP := congrArg (fun x => F x i.2) (hNative p v)
      change first T p i = F (DA.val (fun q => T q 0) p v) i.2 at hT'
      change first U p i = F (DA.val (fun q => U q 0) p v) i.2 at hU'
      rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hT',hU']
      have hk : k i = mvfderiv (𝓡 4) χ p v * F (T p 0) i.2 :=
        congrArg (fun a => mvfderiv (𝓡 4) χ p v * a) hZ
      rw [hk]
      simp only [map_smul,map_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hP ⊢
      exact hP.trans (by ring)
    exact (congrArg iso hProduct).trans (by rw [map_add,map_smul,map_smul])
  have hEnergy (p : P) : energy p = energyP p + 2*fluxP p := by
    change inner ℝ (grad T p) (grad U p) = _
    rw [hGradProduct p,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    dsimp only [χ₂,energyP,fluxP]
    ring
  have hePK : Integrable energyP μK := by
    have hNN (p : P) : 0 ≤ energyP p := by dsimp only [energyP]; positivity
    have hPowInt : Integrable (fun p => ‖grad T p‖^2) μK :=
      hGradK.integrable_norm_pow (by norm_num)
    have hMeas : AEStronglyMeasurable energyP μK :=
      ((hχ.continuous.measurable.pow_const 2).aemeasurable.mul
        (hGradK.aestronglyMeasurable.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
    apply hPowInt.mono' hMeas
    exact Eventually.of_forall fun p => by
      change ‖energyP p‖ ≤ ‖grad T p‖^2
      rw [Real.norm_of_nonneg (hNN p)]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        simpa only [one_pow] using pow_le_pow_left₀ (hχBound p).1 (hχBound p).2 2)
  have hEZ (p : P) (hp : p ∉ s) : energyP p = 0 := by
    by_cases hχ₀ : χ p = 0
    · simp only [energyP,hχ₀,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]
    · have hχNZ : {q : P | χ q ≠ 0} ∈ 𝓝 p :=
        ((isClosed_eq hχ.continuous continuous_const).isOpen_compl).mem_nhds hχ₀
      have hTgerm : ∀ᶠ q in 𝓝 p, T q 0 = 0 := by
        filter_upwards [hsC.isOpen_compl.mem_nhds hp,hχNZ] with q hq hqχ
        have hEq := congrArg (fun F : ASDAdjoint.CovariantTensor E 0 => F q 0) hUeq
        change U q 0 = (χ q)^2 • T q 0 at hEq
        exact (smul_eq_zero.mp (hEq.symm.trans (hU0 q hq))).resolve_left (pow_ne_zero 2 hqχ)
      have hD0 := actual_first_jet_zero_on_zero_germ E J g A.val.val DA T hT p hTgerm
      change first T p = 0 at hD0
      simp only [energyP,grad,hD0,map_zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
  have heP := (integrable_and_integral_of_zero_outside μ s hs energyP hEZ hePK).1
  have hfEq : fluxP = fun p => (1/2:ℝ)*(energy p-energyP p) := by
    funext p
    linarith [hEnergy p]
  have hfI : Integrable fluxP μ := hfEq.symm ▸ (heI'.sub heP).const_mul (1/2:ℝ)
  have hSplit : (∫ p : P, pairing p ∂μ) =
      (∫ p : P, energyP p ∂μ) + 2*(∫ p : P, fluxP p ∂μ) := by
    rw [hGreen]
    have h := congrArg (fun f : P → ℝ => ∫ p, f p ∂μ) (funext hEnergy)
    exact h.trans (by rw [integral_add heP (hfI.const_mul 2),integral_const_mul])
  refine ⟨heP,hfI,hSplit,?_⟩
  intro hΔ0
  have hPair0 : (∫ p : P, pairing p ∂μ) = 0 := by
    have hp0 : pairing =ᵐ[μ] (0 : P → ℝ) := by
      filter_upwards [hΔ0] with p hp
      change Δ T p 0 = 0 at hp
      change inner ℝ (Δ T p 0) (U p 0) = 0
      rw [hp,inner_zero_left]
    exact (integral_congr_ae hp0).trans (integral_zero P ℝ)
  linarith [hSplit,hPair0]

run_cmd recordBoundary "ORIGINAL_EXACT_AXIS_GREEN_AND_SIGNED_CUTOFF_FLUX_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
