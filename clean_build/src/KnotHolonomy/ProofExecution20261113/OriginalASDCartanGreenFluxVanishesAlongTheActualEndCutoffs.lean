import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1055:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8d9ef510aff7_B1055_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
private theorem shell_integrals_tend_to_zero
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (S : ℕ → Set P) (hS : ∀ n, MeasurableSet (S n))
    (hEscape : ∀ p, ∀ᶠ n in atTop, p ∉ S n)
    (M : ℝ≥0∞) (hM : M ≠ ⊤) (hVol : ∀ n, μ (S n) ≤ M)
    (a b : P → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p)
    (C d : ℝ) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (F : ℕ → P → ℝ) (hF : ∀ n, Integrable (F n) μ)
    (hOff : ∀ n p, p ∉ S n → F n p = 0)
    (hFlux : ∀ n p, ‖F n p‖ ≤ C * (a p * (b p + d))) :
    Tendsto (fun n => ∫ p, F n p ∂μ) atTop (𝓝 0) := by
  classical
  have ha2 : Integrable (fun p => a p ^ 2) μ := by
    simpa only [show ∀ p, ‖a p‖ = a p from fun p => Real.norm_of_nonneg (ha0 p)] using ha.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hb2 : Integrable (fun p => b p ^ 2) μ := by
    simpa only [show ∀ p, ‖b p‖ = b p from fun p => Real.norm_of_nonneg (hb0 p)] using hb.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  let aMass : ℕ → ℝ := fun n => ∫ p in S n, a p ^ 2 ∂μ
  let bBound : ℝ := 2 * (∫ p, b p ^ 2 ∂μ) + 2 * d ^ 2 * M.toReal
  have haMass : Tendsto aMass atTop (𝓝 0) := by
    have hD : Tendsto (fun n => ∫ p, (S n).indicator (fun p => a p ^ 2) p ∂μ)
        atTop (𝓝 (∫ _ : P, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun p => a p ^ 2)
      · exact fun n => ha2.aestronglyMeasurable.indicator (hS n)
      · exact ha2
      · intro n
        apply Eventually.of_forall
        intro p
        by_cases hp : p ∈ S n
        · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hp, norm_zero]
          exact sq_nonneg _
      · apply Eventually.of_forall
        intro p
        apply tendsto_const_nhds.congr'
        filter_upwards [hEscape p] with n hn
        exact (Set.indicator_of_notMem hn _).symm
    simpa only [aMass, integral_indicator (hS _), integral_zero] using hD
  have hRoot : Tendsto (fun n => Real.sqrt (aMass n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp haMass
  have hUpper (n : ℕ) :
      ‖∫ p, F n p ∂μ‖ ≤ C * (Real.sqrt (aMass n) * Real.sqrt bBound) := by
    let μn := μ.restrict (S n)
    let bShift : P → ℝ := fun p => b p + d
    have hμn : μn ≤ μ := Measure.restrict_le_self
    letI : IsFiniteMeasure μn := ⟨by
      change μ.restrict (S n) Set.univ < (⊤ : ℝ≥0∞)
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (hVol n) (lt_top_iff_ne_top.mpr hM)⟩
    have han := ha.mono_measure hμn
    have hbn : MemLp bShift 2 μn := (hb.mono_measure hμn).add (memLp_const d)
    have hShift0 (p : P) : 0 ≤ bShift p := add_nonneg (hb0 p) hd
    have hShift2 : Integrable (fun p => bShift p ^ 2) μn := by
      simpa only [show ∀ p, ‖bShift p‖ = bShift p from fun p => Real.norm_of_nonneg (hShift0 p)] using
        hbn.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hShiftIntegral : (∫ p, bShift p ^ 2 ∂μn) ≤ bBound := by
      have hbGlob : (∫ p, b p ^ 2 ∂μn) ≤ ∫ p, b p ^ 2 ∂μ :=
        setIntegral_le_integral hb2 (Eventually.of_forall fun p => sq_nonneg (b p))
      have hVolReal : μn.real Set.univ ≤ M.toReal := by
        change (μ.restrict (S n) Set.univ).toReal ≤ M.toReal
        rw [Measure.restrict_apply_univ]
        exact ENNReal.toReal_mono hM (hVol n)
      calc
        (∫ p, bShift p ^ 2 ∂μn) ≤ ∫ p, 2 * b p ^ 2 + 2 * d ^ 2 ∂μn := by
          refine integral_mono hShift2 (((hb2.mono_measure hμn).const_mul 2).add
            (integrable_const (2 * d^2))) ?_
          intro p
          dsimp only [bShift]
          nlinarith [sq_nonneg (b p - d)]
        _ = 2 * (∫ p, b p ^ 2 ∂μn) + (2 * d ^ 2) * μn.real Set.univ := by
          rw [integral_add ((hb2.mono_measure hμn).const_mul 2) (integrable_const _),
            integral_const_mul, integral_const, smul_eq_mul, mul_comm (μn.real Set.univ)]
        _ ≤ bBound := add_le_add (mul_le_mul_of_nonneg_left hbGlob (by norm_num))
          (mul_le_mul_of_nonneg_left hVolReal (by positivity))
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μn) Real.HolderConjugate.two_two
      (Eventually.of_forall ha0) (Eventually.of_forall hShift0)
      (by simpa using han) (by simpa using hbn)
    have hCS : (∫ p, a p * bShift p ∂μn) ≤
        Real.sqrt (aMass n) * Real.sqrt (∫ p, bShift p ^ 2 ∂μn) := by
      simpa only [aMass, μn, Real.sqrt_eq_rpow, Real.rpow_two] using hH
    have hNorm : (∫ p, ‖F n p‖ ∂μ) = ∫ p, ‖F n p‖ ∂μn := by
      rw [← integral_indicator (hS n)]
      congr 1
      funext p
      by_cases hp : p ∈ S n
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, hOff n p hp, norm_zero]
    calc
      ‖∫ p, F n p ∂μ‖ ≤ ∫ p, ‖F n p‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ p, ‖F n p‖ ∂μn := hNorm
      _ ≤ ∫ p, C * (a p * bShift p) ∂μn :=
        integral_mono ((hF n).norm.mono_measure hμn)
          ((han.integrable_mul hbn).const_mul C) (hFlux n)
      _ = C * (∫ p, a p * bShift p ∂μn) := integral_const_mul _ _
      _ ≤ C * (Real.sqrt (aMass n) * Real.sqrt bBound) :=
        mul_le_mul_of_nonneg_left
          (hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hShiftIntegral)
            (Real.sqrt_nonneg _))) hC
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hUpper
  simpa only [zero_mul, mul_zero] using (hRoot.mul_const (Real.sqrt bBound)).const_mul C

run_cmd recordBoundary "SHELL_CAUCHY_SCHWARZ_READY"

private theorem energy_integrals_recover_full_energy
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (χ : ℕ → P → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hRange : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1)
    (hEv : ∀ p, ∀ᶠ n in atTop, χ n p = 1)
    (e : P → ℝ) (he : Integrable e μ) (he0 : ∀ p, 0 ≤ e p) :
    Tendsto (fun n => ∫ p, (χ n p)^2 * e p ∂μ) atTop (𝓝 (∫ p, e p ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence e
  · intro n
    exact ((hχ n).pow_const 2).aestronglyMeasurable.mul he.aestronglyMeasurable
  · exact he
  · intro n
    apply Eventually.of_forall
    intro p
    have hSq : (χ n p)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ (hRange n p).1 zero_le_one).2 (hRange n p).2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (he0 p))]
    exact mul_le_of_le_one_left (he0 p) hSq
  · apply Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [hEv p] with n hn
    rw [hn, one_pow, one_mul]

run_cmd recordBoundary "ENERGY_DCT_READY"

set_option linter.style.haveILetI false in
private theorem actual_scalar_zero_coordinates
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
      CovariantSobolev.weightedJet ad g D b (fun _ => 1) T 0 q =
        WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => R (T q 0) i.2) := by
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
  apply PiLp.ext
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

run_cmd recordBoundary "NATIVE_ZEROTH_READOUT_READY"

set_option linter.style.haveILetI false in
theorem the_same_original_cartan_asymptotic_cutoff_flux_vanishes_and_harmonic_energy_is_zero :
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
    let cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e (z : cyl) =>
      ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
    ∀ (region : Bool → Set P) (time : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
        time e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (time e)) →
      let step : Bool → ℝ → P → ℝ := by
        classical
        exact fun e a q =>
          if q ∈ region e then Real.smoothTransition (time e q - a) else 0;
      let χ : ℕ → P → ℝ := fun n q =>
        1 - step false (3+(n : ℝ)) q - step true (3+(n : ℝ)) q;
      let shell : ℕ → Set P := fun n =>
        {q | ∃ e : Bool, q ∈ region e ∧ time e q ∈ Icc (3+(n : ℝ)) (4+(n : ℝ))};
      ∀ (T V ζ : ASDAdjoint.CovariantTensor E 0) (c : ℝ),
        T = (fun q => V q + c • (step false 2 q • ζ q)) →
        (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) →
        CovariantSobolev.SmoothTensor ad T → MemLp (zero V) 2 μ → MemLp (grad T) 2 μ →
        (∀ᵐ q ∂μ, Δ T q 0 = 0) →
        (∀ n, ∃ W : Core, W.val.val = (fun q => (χ n q)^2 • T q) ∧
          IsCompact (closure (ambient '' {q : P | W.val.val q 0 ≠ 0}))) →
        let cut := fun (n : ℕ) (p : P) => iso (WithLp.toLp 2
          (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
            mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
              zero T p ((fun j => Fin.elim0 j), i.2)));
        let flux := fun (n : ℕ) (q : P) => χ n q * inner ℝ (grad T q) (cut n q);
        let energy := fun (n : ℕ) (q : P) => (χ n q)^2 * ‖grad T q‖^2;
        (∀ n, Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
          (∫ q : P, energy n q ∂μ) = -2 * ∫ q : P, flux n q ∂μ) ∧
        Tendsto (fun n => ∫ q : P, flux n q ∂μ) atTop (𝓝 0) ∧
        (∫ q : P, ‖grad T q‖^2 ∂μ) = 0 ∧
        (∀ᵐ q ∂μ, grad T q = 0) := by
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
  intro hFixed hS A DA region time hOpen hDisjoint hRegion hTime hTimeMeas T V ζ c
    hTValue hζ hT hV₂ hGrad₂ hΔ hTest
  let ad := ASDAdjoint.AdjointModel
  let β := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry r
  let ambient : P → X := fun p => p.val
  let Δ := scalarNativeDeltaCore E J g A.val.val DA
  let zero := fun (Z : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) Z (0 : ℕ)
  let grad := fun (Z : ASDAdjoint.CovariantTensor E 0) (p : P) =>
    iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) Z (1 : ℕ) p)
  let step : Bool → ℝ → P → ℝ := fun e a p =>
    if p ∈ region e then Real.smoothTransition (time e p - a) else 0
  let χ : ℕ → P → ℝ := fun n p =>
    1 - step false (3+(n : ℝ)) p - step true (3+(n : ℝ)) p
  let slab := fun e (n : ℕ) =>
    {p : P | p ∈ region e ∧ time e p ∈ Icc (3+(n : ℝ)) (4+(n : ℝ))}
  let shell : ℕ → Set P := fun n => {p | ∃ e : Bool, p ∈ slab e n}
  let I := CovariantSobolev.JetIndex (n := 4) (r := r) 0 1
  let derivative := fun n (p : P) (i : I) =>
    mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩))
  let cut := fun (n : ℕ) (p : P) => iso (WithLp.toLp 2
    (fun i : I => derivative n p i * zero T p ((fun j => Fin.elim0 j), i.2)))
  let flux := fun (n : ℕ) (p : P) => χ n p * inner ℝ (grad T p) (cut n p)
  let energy := fun (n : ℕ) (p : P) => (χ n p)^2 * ‖grad T p‖^2
  change (∀ n, Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
      (∫ p, energy n p ∂μ) = -2 * ∫ p, flux n p ∂μ) ∧
    Tendsto (fun n => ∫ p, flux n p ∂μ) atTop (𝓝 0) ∧
    (∫ p, ‖grad T p‖^2 ∂μ) = 0 ∧ (∀ᵐ p ∂μ, grad T p = 0)
  obtain ⟨Λ, _, hΛ, hLcut, hLχ, hLEv, ⟨B, hB, hLUnit⟩, _⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hS region time hOpen hDisjoint hRegion hTime
  let χL : ℕ → P → ℝ := fun n p => 1 - Λ false (3+(n : ℝ)) p.val - Λ true (3+(n : ℝ)) p.val
  have hStep (e : Bool) (a : ℝ) (ha : 1 < a) (p : P) : Λ e a p.val = step e a p := by
    by_cases hp : p ∈ region e
    · obtain ⟨z, hz, htz, rfl⟩ := (hRegion e p).mp hp
      simp only [step, ite_eq_left hp, hTime e z hz htz]
      exact (hΛ e a ha).2.1 z
    · have hn : p ∉ tsupport (fun q : P => Λ e a q.val) :=
        fun hs => hp ((hLcut e a ha).2.1 hs)
      have hz : (fun q : P => Λ e a q.val) p = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun q : P => Λ e a q.val) hn
      simpa only [step, ite_eq_right hp] using hz
  have hχEq (n : ℕ) : χL n = χ n := by
    have ha : (1 : ℝ) < 3 + (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    funext p
    change 1 - Λ false (3+(n : ℝ)) p.val - Λ true (3+(n : ℝ)) p.val =
      1 - step false (3+(n : ℝ)) p - step true (3+(n : ℝ)) p
    rw [hStep false _ ha p, hStep true _ ha p]
  have hSmooth (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ n) :=
    hχEq n ▸ (hLχ n).1
  have hRange (n : ℕ) (p : P) : 0 ≤ χ n p ∧ χ n p ≤ 1 :=
    hχEq n ▸ (hLχ n).2.1 p
  have hEv (p : P) : ∀ᶠ n in atTop, χ n p = 1 := by
    filter_upwards [hLEv p] with n hn
    have hn' : χL n p = 1 := hn.eq_of_nhds
    rw [← hχEq n]
    exact hn'
  have hDO (n : ℕ) (p : P) (hp : p ∉ shell n) : mvfderiv (𝓡 4) (χ n) p = 0 := by
    rw [← hχEq n]
    exact (hLχ n).2.2.2.2 p (fun e h => hp ⟨e, h⟩)
  have hDerivative (n : ℕ) (p : P) (i : I) : |derivative n p i| ≤ B := by
    let j := i.1 ⟨0, by decide⟩
    change |mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p j)| ≤ B
    rw [← hχEq n]
    exact hLUnit n p _ (original_preferred_metric_frame_has_native_unit_length g p j)
  have hStepRange (p : P) : 0 ≤ step false 2 p ∧ step false 2 p ≤ 1 := by
    rw [← hStep false 2 (by norm_num) p]
    exact (hLcut false 2 (by norm_num)).2.2.1 p
  have hΔ₂ : MemLp (zero (Δ T)) 2 μ := by
    have hAe : (fun _ : P => 0) =ᵐ[μ] zero (Δ T) := by
      filter_upwards [hΔ] with p hp
      change 0 = CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) (Δ T) 0 p
      rw [actual_scalar_zero_coordinates E J g DA.val (Δ T) p, hp, map_zero]
      rfl
    exact (memLp_congr_ae hAe).mp MemLp.zero'
  have hGreen (n : ℕ) : Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
      (∫ p, energy n p ∂μ) = -2 * ∫ p, flux n p ∂μ := by
    obtain ⟨W, hW, hK⟩ := hTest n
    let U := W.val.val
    let μK := μ.restrict (ambient ⁻¹' closure (ambient '' {p : P | U p 0 ≠ 0}))
    have hΔK : MemLp (zero (Δ T)) 2 μK := hΔ₂.mono_measure Measure.restrict_le_self
    have hGradK : MemLp (grad T) 2 μK := hGrad₂.mono_measure Measure.restrict_le_self
    have h := OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hFixed hS A DA T W hT hK hΔK hGradK
    obtain ⟨he, hf, _, hs⟩ := h.2.2.2 (χ n) (hSmooth n) (hRange n) hW
    exact ⟨hf, he, hs hΔ⟩
  have hZeroLin (p : P) :
      zero T p = zero V p + (c * step false 2 p) • zero ζ p := by
    have ht := congrArg (fun Z : ASDAdjoint.CovariantTensor E 0 => Z p 0) hTValue
    change T p 0 = V p 0 + c • (step false 2 p • ζ p 0) at ht
    change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 0 p =
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 0 p +
        (c * step false 2 p) • CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) ζ 0 p
    rw [actual_scalar_zero_coordinates E J g DA.val T p,
      actual_scalar_zero_coordinates E J g DA.val V p,
      actual_scalar_zero_coordinates E J g DA.val ζ p, ht, smul_smul, map_add, map_smul] <;> rfl
  have hZeroBound (p : P) : ‖zero T p‖ ≤ ‖zero V p‖ + |c| := by
    rw [hZeroLin p]
    by_cases hp : p ∈ region false
    · calc
        _ ≤ ‖zero V p‖ + ‖(c * step false 2 p) • zero ζ p‖ := norm_add_le _ _
        _ = ‖zero V p‖ + |c| * (step false 2 p * ‖zero ζ p‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hStepRange p).1, mul_assoc]
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (abs_nonneg c) <|
          (mul_le_of_le_one_left (norm_nonneg _) (hStepRange p).2).trans (hζ p hp)) _
    · rw [show step false 2 p = 0 by simp only [step, ite_eq_right hp], mul_zero, zero_smul, add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)
  let C := Real.sqrt (Fintype.card I : ℝ) * B
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB.le
  have hCutBound (n : ℕ) (p : P) : ‖cut n p‖ ≤ C * ‖zero T p‖ := by
    have hc (i : I) : ‖derivative n p i * zero T p ((fun j => Fin.elim0 j), i.2)‖ ≤
        B * ‖zero T p‖ := by
      rw [norm_mul, Real.norm_eq_abs (derivative n p i)]
      exact mul_le_mul (hDerivative n p i) (PiLp.norm_apply_le (zero T p) _)
        (norm_nonneg _) hB.le
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    change ‖iso (WithLp.toLp 2 _)‖ ^ 2 ≤ _
    rw [iso.norm_map, PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : I, (B * ‖zero T p‖)^2 :=
        Finset.sum_le_sum fun i _ =>
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mpr (hc i)
      _ = (C * ‖zero T p‖)^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [C, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hFluxOff (n : ℕ) (p : P) (hp : p ∉ shell n) : flux n p = 0 := by
    have hCut : cut n p = 0 := by
      change iso (WithLp.toLp 2 _) = 0
      rw [← iso.map_zero]
      congr 1
      apply PiLp.ext
      intro i
      change derivative n p i * zero T p ((fun j => Fin.elim0 j), i.2) = 0
      simp only [derivative, hDO n p hp, zero_apply, zero_mul]
    change χ n p * inner ℝ (grad T p) (cut n p) = _
    rw [hCut, inner_zero_right, mul_zero]
  have hFluxBound (n : ℕ) (p : P) :
      ‖flux n p‖ ≤ C * (‖grad T p‖ * (‖zero V p‖ + |c|)) := by
    calc
      _ ≤ |inner ℝ (grad T p) (cut n p)| := by
        change ‖χ n p * inner ℝ (grad T p) (cut n p)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hRange n p).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hRange n p).2
      _ ≤ ‖grad T p‖ * ‖cut n p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖grad T p‖ * (C * (‖zero V p‖ + |c|)) :=
        mul_le_mul_of_nonneg_left ((hCutBound n p).trans
          (mul_le_mul_of_nonneg_left (hZeroBound p) hC)) (norm_nonneg _)
      _ = _ := by ring
  have hSlabMeas (e : Bool) (n : ℕ) : MeasurableSet (slab e n) :=
    (hOpen e).measurableSet.inter ((hTimeMeas e) measurableSet_Icc)
  have hShellEq (n : ℕ) : shell n = slab false n ∪ slab true n := by
    ext p
    constructor
    · rintro ⟨e, hp⟩
      cases e
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨false, hp⟩
      · exact ⟨true, hp⟩
  have hShellMeas (n : ℕ) : MeasurableSet (shell n) :=
    hShellEq n ▸ (hSlabMeas false n).union (hSlabMeas true n)
  obtain ⟨_, _, _, _, _, M, hM, hVol⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hS region time hOpen hRegion hTime
  have hShellBound (n : ℕ) : μ (shell n) ≤ M + M := by
    rw [hShellEq n]
    exact (measure_union_le _ _).trans (add_le_add (hVol false n) (hVol true n))
  have hOff (p : P) : ∀ᶠ n in atTop, p ∉ shell n := by
    have hLarge : ∀ᶠ n : ℕ in atTop, max (time false p) (time true p) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [hLarge] with n hn
    rintro ⟨e, _, ht, _⟩
    have hle : time e p ≤ max (time false p) (time true p) := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith
  have hFluxLim := shell_integrals_tend_to_zero shell hShellMeas hOff (M + M)
    (ENNReal.add_ne_top.mpr ⟨hM.ne, hM.ne⟩) hShellBound
    (fun p => ‖grad T p‖) (fun p => ‖zero V p‖) hGrad₂.norm hV₂.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    C |c| hC (abs_nonneg _) flux (fun n => (hGreen n).1) hFluxOff hFluxBound
  have hGradInt : Integrable (fun p => ‖grad T p‖^2) μ :=
    hGrad₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hEnergyLim := energy_integrals_recover_full_energy χ
    (fun n => (hSmooth n).continuous.measurable) hRange hEv _ hGradInt (fun _ => sq_nonneg _)
  have hEnergyZero : Tendsto (fun n => ∫ p, energy n p ∂μ) atTop (𝓝 0) := by
    have h := hFluxLim.const_mul (-2)
    simp only [mul_zero] at h
    exact h.congr (fun n => (hGreen n).2.2.symm)
  have hZero : (∫ p, ‖grad T p‖^2 ∂μ) = 0 := tendsto_nhds_unique hEnergyLim hEnergyZero
  refine ⟨hGreen, hFluxLim, hZero, ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (‖grad T p‖)) hGradInt).mp hZero
  filter_upwards [hz] with p hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

run_cmd recordBoundary "NATIVE_GREEN_AND_CARTAN_ENERGY_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs
