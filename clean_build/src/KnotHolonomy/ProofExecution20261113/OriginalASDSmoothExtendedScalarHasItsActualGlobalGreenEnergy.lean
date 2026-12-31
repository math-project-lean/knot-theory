import KnotHolonomy.ProofExecution20261113.OriginalASDCartanEnergyVanishesFromItsActualSignedCutoffIdentities
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestHasActualDeletedAxisH1Approximants
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenPassesBothActualJetsToItsCutoff
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothExtendedScalarHasItsActualGlobalGreenEnergy

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1372:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1372_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_33d0c1f75995_B1372_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"





private def nativeCoreName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

local macro "nativeJetAdd" : term =>
  pure (Lean.mkIdent (nativeCoreName "weightedJet_add"))
local macro "nativeJetSmul" : term =>
  pure (Lean.mkIdent (nativeCoreName "weightedJet_smul"))
local macro "nativeSmoothSmul" : term =>
  pure (Lean.mkIdent (nativeCoreName "smooth_smul"))
local macro "nativeCoreAdd" : term =>
  pure (Lean.mkIdent (nativeCoreName "core_add"))
local macro "nativeCoreSmul" : term =>
  pure (Lean.mkIdent (nativeCoreName "core_smul"))

elab "green1372Aux% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private theorem combine_coefficient_limits
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure P) (c : ℝ) (f g : ℕ → P → F) (v w : P → F)
    (hfv : Tendsto (fun n => eLpNorm (f n - v) 2 μ) atTop (𝓝 0))
    (hgw : Tendsto (fun n => eLpNorm (g n - w) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((f n + c • g n) - (v + c • w)) 2 μ) atTop (𝓝 0) := by
  have hscaled : Tendsto (fun n => ‖c‖ₑ * eLpNorm (g n - w) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) hgw
      (Or.inr (enorm_ne_top : ‖c‖ₑ ≠ ⊤))
  have hb : Tendsto (fun n => eLpNorm (f n - v) 2 μ + ‖c‖ₑ * eLpNorm (g n - w) 2 μ)
      atTop (𝓝 0) := by simpa only [add_zero] using hfv.add hscaled
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le)
  intro n
  have he : (f n + c • g n) - (v + c • w) = (f n - v) + c • (g n - w) := by
    rw [smul_sub]
    abel
  change eLpNorm ((f n + c • g n) - (v + c • w)) 2 μ ≤
    eLpNorm (f n - v) 2 μ + ‖c‖ₑ * eLpNorm (g n - w) 2 μ
  rw [he, ← eLpNorm_const_smul c (g n - w) 2 μ]
  exact eLpNorm_add_le (by norm_num)

private theorem signed_cutoff_integral_limit
    {P : Type*} [MeasurableSpace P] {μ : Measure P} (χ : ℕ → P → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hRange : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1)
    (hEv : ∀ p, ∀ᶠ n in atTop, χ n p = 1)
    (f : P → ℝ) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ p, (χ n p)^2 * f p ∂μ) atTop (𝓝 (∫ p, f p ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => ‖f p‖)
  · intro n
    exact ((hχ n).pow_const 2).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    apply Eventually.of_forall
    intro p
    have hSq : (χ n p)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ (hRange n p).1 zero_le_one).2 (hRange n p).2
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (χ n p))]
    exact mul_le_of_le_one_left (norm_nonneg _) hSq
  · apply Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [hEv p] with n hn
    rw [hn, one_pow, one_mul]

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_smooth_extended_scalar_obeys_the_global_native_green_energy :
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
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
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
      let Δ := scalarNativeDeltaCore E J g A.val.val DA;
      ∀ (V ζ : ASDAdjoint.CovariantTensor E 0) (c : ℝ),
        let C : ASDAdjoint.CovariantTensor E 0 := fun q => step false 2 q • ζ q;
        let T : ASDAdjoint.CovariantTensor E 0 := V + c • C;
        CovariantSobolev.SmoothTensor ad V →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 V →
        CovariantSobolev.SmoothTensor ad C →
        CovariantSobolev.SmoothTensor ad T →
        (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) →
        (∀ q : P, ‖C q 0‖ ≤ 1) →
        MemLp (zero V) 2 μ → MemLp (grad V) 2 μ →
        MemLp (zero C) ∞ μ → MemLp (grad C) 2 μ →
        MemLp (grad T) 2 μ → MemLp (zero (Δ T)) 2 μ →
        let pair := fun q : P => inner ℝ (zero (Δ T) q) (zero T q);
        Integrable pair μ →
        let cut := fun (n : ℕ) (p : P) => iso (WithLp.toLp 2
          (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
            mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
              zero T p ((fun j => Fin.elim0 j), i.2)));
        let flux := fun (n : ℕ) (q : P) => χ n q * inner ℝ (grad T q) (cut n q);
        let energy := fun (n : ℕ) (q : P) => (χ n q)^2 * ‖grad T q‖^2;
        (∀ n, Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
          (∫ q : P, (χ n q)^2 * pair q ∂μ) =
            (∫ q : P, energy n q ∂μ) + 2 * ∫ q : P, flux n q ∂μ) ∧
        Tendsto (fun n => ∫ q : P, flux n q ∂μ) atTop (𝓝 0) ∧
        (∫ q : P, pair q ∂μ) = ∫ q : P, ‖grad T q‖^2 ∂μ := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  intro hTan hS A DA region time hOpen hDisjoint hRegion hTime hTimeMeas V ζ c
    hVSmooth hVOrb hCSmooth hTSmooth hζ hCBound hV₂ hGV₂ hCInf hGC₂ hGrad₂ hDelta₂ hPair
  let ad := ASDAdjoint.AdjointModel
  let β := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry r
  let zero := fun (Z : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) Z (0 : ℕ)
  let grad := fun (Z : ASDAdjoint.CovariantTensor E 0) (p : P) =>
    iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) Z (1 : ℕ) p)
  let step : Bool → ℝ → P → ℝ := fun e a p =>
    if p ∈ region e then Real.smoothTransition (time e p - a) else 0
  let C : ASDAdjoint.CovariantTensor E 0 := fun p => step false 2 p • ζ p
  let T : ASDAdjoint.CovariantTensor E 0 := V + c • C
  let Δ := scalarNativeDeltaCore E J g A.val.val DA
  let pair : P → ℝ := fun p => inner ℝ (zero (Δ T) p) (zero T p)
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
    (∫ p, (χ n p)^2 * pair p ∂μ) = (∫ p, energy n p ∂μ) + 2 * ∫ p, flux n p ∂μ) ∧
    Tendsto (fun n => ∫ p, flux n p ∂μ) atTop (𝓝 0) ∧
    (∫ p, pair p ∂μ) = ∫ p, ‖grad T p‖^2 ∂μ
  have hTValue : T = (fun p => V p + c • (step false 2 p • ζ p)) := rfl
  obtain ⟨Λ, _, hΛ, hLcut, hLχ, hLEv, ⟨B, hB, hLUnit⟩, hAmbient, _⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hS region time hOpen hDisjoint hRegion hTime
  let χA : ℕ → Completion.Ambient disk → ℝ := fun n x =>
    1 - Λ false (3+(n : ℝ)) x - Λ true (3+(n : ℝ)) x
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
  have hZeroLin (p : P) :
      zero T p = zero V p + (c * step false 2 p) • zero ζ p := by
    have ht := congrArg (fun Z : ASDAdjoint.CovariantTensor E 0 => Z p 0) hTValue
    change T p 0 = V p 0 + c • (step false 2 p • ζ p 0) at ht
    change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 0 p =
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) V 0 p +
        (c * step false 2 p) • CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) ζ 0 p
    rw [(cartan1055% "actual_scalar_zero_coordinates") E J g DA.val T p,
      (cartan1055% "actual_scalar_zero_coordinates") E J g DA.val V p,
      (cartan1055% "actual_scalar_zero_coordinates") E J g DA.val ζ p, ht, smul_smul, map_add, map_smul] <;> rfl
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
  let Cflux := Real.sqrt (Fintype.card I : ℝ) * B
  have hCflux : 0 ≤ Cflux := mul_nonneg (Real.sqrt_nonneg _) hB.le
  have hCutBound (n : ℕ) (p : P) : ‖cut n p‖ ≤ Cflux * ‖zero T p‖ := by
    have hc (i : I) : ‖derivative n p i * zero T p ((fun j => Fin.elim0 j), i.2)‖ ≤
        B * ‖zero T p‖ := by
      rw [norm_mul, Real.norm_eq_abs (derivative n p i)]
      exact mul_le_mul (hDerivative n p i) (PiLp.norm_apply_le (zero T p) _)
        (norm_nonneg _) hB.le
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCflux (norm_nonneg _))).mp
    change ‖iso (WithLp.toLp 2 _)‖ ^ 2 ≤ _
    rw [iso.norm_map, PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : I, (B * ‖zero T p‖)^2 :=
        Finset.sum_le_sum fun i _ =>
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mpr (hc i)
      _ = (Cflux * ‖zero T p‖)^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Cflux, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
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
      ‖flux n p‖ ≤ Cflux * (‖grad T p‖ * (‖zero V p‖ + |c|)) := by
    calc
      _ ≤ |inner ℝ (grad T p) (cut n p)| := by
        change ‖χ n p * inner ℝ (grad T p) (cut n p)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hRange n p).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hRange n p).2
      _ ≤ ‖grad T p‖ * ‖cut n p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖grad T p‖ * (Cflux * (‖zero V p‖ + |c|)) :=
        mul_le_mul_of_nonneg_left ((hCutBound n p).trans
          (mul_le_mul_of_nonneg_left (hZeroBound p) hCflux)) (norm_nonneg _)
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
  obtain ⟨_, _, _, _, hProduct, M, hM, hVol⟩ :=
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
  run_tac liftM (recordBoundary "SAME_MOVING_CUTOFF_AND_SHELLS")
  let ambient : P → Completion.Ambient disk := Subtype.val
  let band (a b : ℝ) : Set P := {q | q ∈ region false ∧ time false q ∈ Icc a b}
  let base := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
    (ASDGeometry.endKnot (K := K) false) (ν : ℝ)
  have hBase : base Set.univ < ⊤ := by
    have hUnit : (volume : Measure ℝ) (Icc 3 4) = 1 := by
      rw [Real.volume_Icc]
      norm_num
    have hUnitMass : μ (band 3 4) = base Set.univ :=
      (hProduct false 3 4 (by norm_num) (by norm_num)).trans (by rw [hUnit,mul_one])
    have hLe : μ (band 3 4) ≤ M := by
      simpa only [band,Nat.cast_zero,add_zero] using hVol false 0
    rw [← hUnitMass]
    exact hLe.trans_lt hM
  have hZeroCLin (p : P) : zero C p = step false 2 p • zero ζ p := by
    change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) C 0 p =
      step false 2 p • CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) ζ 0 p
    rw [(green1372Aux% "actual_scalar_zero_coordinates") E J g DA.val C p,
      (green1372Aux% "actual_scalar_zero_coordinates") E J g DA.val ζ p]
    apply PiLp.ext
    intro i
    change CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
      (step false 2 p • ζ p 0) i.2 = _
    simp only [PiLp.smul_apply,map_smul,ad,β] <;> rfl
  have hCFinite (n : ℕ) : MemLp (zero C) 2
      (μ.restrict (ambient ⁻¹' tsupport (χA n))) := by
    let a := 4 + (n : ℝ)
    let bandN := band 2 a
    have hMass : μ bandN < ⊤ := by
      have ha : (2 : ℝ) ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hMassEq : μ bandN = base univ * (volume : Measure ℝ) (Icc 2 a) :=
        hProduct false 2 a (by norm_num) ha
      rw [hMassEq,Real.volume_Icc]
      exact ENNReal.mul_lt_top hBase ENNReal.ofReal_lt_top
    have hBand : MeasurableSet bandN :=
      (hOpen false).measurableSet.inter ((hTimeMeas false) measurableSet_Icc)
    have hClosed : IsClosed (ambient ⁻¹' tsupport (χA n)) :=
      isClosed_closure.preimage continuous_subtype_val
    have hSupp : MeasurableSet (ambient ⁻¹' tsupport (χA n)) :=
      @IsClosed.measurableSet P (ambient ⁻¹' tsupport (χA n)) _ (borel P) (by infer_instance) hClosed
    have hInd : MemLp (bandN.indicator (fun _ => (1 : ℝ))) 2 μ :=
      memLp_indicator_const 2 hBand 1 (Or.inr hMass.ne)
    apply (hInd.mono_measure Measure.restrict_le_self).mono'
      (hCInf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hSupp] with p hp
    change ‖zero C p‖ ≤ bandN.indicator (fun _ => (1 : ℝ)) p
    rw [hZeroCLin p]
    by_cases hIn : p ∈ bandN
    · rw [indicator_of_mem hIn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hStepRange p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hStepRange p).2).trans (hζ p hIn.1)
    · have hstep : step false 2 p = 0 := by
        by_cases hr : p ∈ region false
        · obtain ⟨z, hz, ht, hpoint⟩ := (hRegion false p).mp hr
          have hEnd : ASDGeometry.openEndMap (d := disk) false z ∈ tsupport (χA n) := by
            rw [← hpoint] at hp
            exact hp
          have hCap : time false p ≤ a := by
            rw [← hpoint, hTime false z hz ht]
            exact (hAmbient n).2.2.2.2 false z hEnd
          have hLow : time false p ≤ 2 := by
            apply le_of_not_ge
            intro hge
            exact hIn ⟨hr,hge,hCap⟩
          simp only [step, ite_eq_left hr]
          exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hLow)
        · simp only [step, ite_eq_right hr]
      simp only [hstep,zero_smul,norm_zero,indicator_of_notMem hIn,le_refl]
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1
  let cutTensor (n : ℕ) (Z : ASDAdjoint.CovariantTensor E 0) :
      ASDAdjoint.CovariantTensor E 0 := fun p => (χA n (ambient p))^2 • Z p
  have hAddCut (n : ℕ) : cutTensor n T = cutTensor n V + c • cutTensor n C := by
    funext p
    change (χA n (ambient p))^2 • (V p + c • C p) =
      (χA n (ambient p))^2 • V p + c • ((χA n (ambient p))^2 • C p)
    rw [smul_add,smul_comm ((χA n (ambient p))^2) c (C p)]
  have hZeroComb (F H : ASDAdjoint.CovariantTensor E 0)
      (hF : CovariantSobolev.SmoothTensor ad F) (hH : CovariantSobolev.SmoothTensor ad H) :
      zero (F + c • H) = zero F + c • zero H := by
    have hCH := nativeSmoothSmul E J H hH c
    change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) (F + c • H) 0 = _
    rw [nativeJetAdd E J g A.val.val DA F (c • H) hF hCH 0,
      nativeJetSmul E J g A.val.val DA H hH c 0]
  have hGradComb (F H : ASDAdjoint.CovariantTensor E 0)
      (hF : CovariantSobolev.SmoothTensor ad F) (hH : CovariantSobolev.SmoothTensor ad H) :
      grad (F + c • H) = grad F + c • grad H := by
    have hCH := nativeSmoothSmul E J H hH c
    funext p
    change iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) (F + c • H) 1 p) = _
    rw [nativeJetAdd E J g A.val.val DA F (c • H) hF hCH 1,
      nativeJetSmul E J g A.val.val DA H hH c 1]
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,grad,ad,β]
  have hGreen (n : ℕ) : Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
      (∫ p, (χ n p)^2 * pair p ∂μ) =
        (∫ p, energy n p ∂μ) + 2 * ∫ p, flux n p ∂μ := by
    have hχA (p : P) : χA n (ambient p) = χ n p := congrFun (hχEq n) p
    have hrange (p : P) : 0 ≤ χA n (ambient p) ∧ χA n (ambient p) ≤ 1 := by
      rw [hχA p]
      exact hRange n p
    have hDbound : ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : Fin 4) (p : P),
        |mvfderiv (𝓡 4) (fun q : P => χA n (ambient q)) p (CovariantSobolev.metricFrame g p i)| ≤ D :=
      ⟨B,hB.le,fun i p => hLUnit n p _ (original_preferred_metric_frame_has_native_unit_length g p i)⟩
    let UV := cutTensor n V
    let UC := cutTensor n C
    let U := cutTensor n T
    let U' : ASDAdjoint.CovariantTensor E 0 := fun p => (χ n p)^2 • T p
    have hUU : U = U' :=
      congrArg (fun (a : P → ℝ) => fun p => (a p)^2 • T p) (hχEq n)
    have hUV : CovariantSobolev.SmoothTensor ad UV ∧ MemLp (zero UV) 2 μ ∧
        MemLp (grad UV) 2 μ ∧ ∃ W : ℕ → Core,
          (∀ m, let Sₘ := closure (ambient '' {q : P | (W m).val.val q 0 ≠ 0})
            IsCompact Sₘ ∧ Sₘ ⊆ tsupport (χA n) ∧ Disjoint Sₘ (range (Completion.surfaceMap disk))) ∧
          (∀ q, ∀ᶠ m in atTop, (W m).val.val q = UV q) ∧
          Tendsto (fun m => eLpNorm (zero (W m).val.val - zero UV) 2 μ) atTop (𝓝 0) ∧
          Tendsto (fun m => eLpNorm (grad (W m).val.val - grad UV) 2 μ) atTop (𝓝 0) := by
      have h := OriginalAmbientCutoffTestHasActualDeletedAxisH1Approximants.the_same_ambient_cutoff_test_has_actual_deleted_axis_approximation_in_both_jets
        S hTan hS A DA (χA n) (hAmbient n).1 (hAmbient n).2.1 hrange hDbound V hVSmooth hVOrb
        (hV₂.mono_measure Measure.restrict_le_self) (hGV₂.mono_measure Measure.restrict_le_self)
      exact h
    have hUC : CovariantSobolev.SmoothTensor ad UC ∧ MemLp (zero UC) 2 μ ∧
        MemLp (grad UC) 2 μ ∧ ∃ W : ℕ → Core,
          (∀ m, let Sₘ := closure (ambient '' {q : P | (W m).val.val q 0 ≠ 0})
            IsCompact Sₘ ∧ Sₘ ⊆ tsupport (χA n) ∧ Disjoint Sₘ (range (Completion.surfaceMap disk))) ∧
          (∀ q, ∀ᶠ m in atTop, (W m).val.val q = UC q) ∧
          Tendsto (fun m => eLpNorm (zero (W m).val.val - zero UC) 2 μ) atTop (𝓝 0) ∧
          Tendsto (fun m => eLpNorm (grad (W m).val.val - grad UC) 2 μ) atTop (𝓝 0) := by
      have h := OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants.the_same_locally_bounded_native_scalar_cutoff_has_both_actual_deleted_axis_core_jet_limits
        S hTan hS A DA (χA n) (hAmbient n).1 (hAmbient n).2.1 hrange hDbound C hCSmooth
        ⟨1,zero_le_one,fun q _ => hCBound q⟩ (hCFinite n) (hGC₂.mono_measure Measure.restrict_le_self)
      exact h
    obtain ⟨hUVS,hUV₀,hUV₁,WV,hKV,_,hWV₀,hWV₁⟩ := hUV
    obtain ⟨hUCS,hUC₀,hUC₁,WC,hKC,_,hWC₀,hWC₁⟩ := hUC
    let W (m : ℕ) : Core := nativeCoreAdd E J S.atlas g μ A.val.val DA 0 1
      (WV m) (nativeCoreSmul E J S.atlas g μ A.val.val DA 0 1 c (WC m))
    have hWVal (m : ℕ) : (W m).val.val = (WV m).val.val + c • (WC m).val.val := rfl
    have hW₀ (m : ℕ) : zero (W m).val.val = zero (WV m).val.val + c • zero (WC m).val.val :=
      (congrArg zero (hWVal m)).trans
        (hZeroComb _ _ (WV m).val.property.1 (WC m).val.property.1)
    have hW₁ (m : ℕ) : grad (W m).val.val = grad (WV m).val.val + c • grad (WC m).val.val :=
      (congrArg grad (hWVal m)).trans
        (hGradComb _ _ (WV m).val.property.1 (WC m).val.property.1)
    have hU₀ : zero U = zero UV + c • zero UC :=
      (congrArg zero (hAddCut n)).trans (hZeroComb UV UC hUVS hUCS)
    have hU₁ : grad U = grad UV + c • grad UC :=
      (congrArg grad (hAddCut n)).trans (hGradComb UV UC hUVS hUCS)
    have hCompact (m : ℕ) : IsCompact (closure (ambient '' {q : P | (W m).val.val q 0 ≠ 0})) := by
      let sv := closure (ambient '' {q : P | (WV m).val.val q 0 ≠ 0})
      let sc := closure (ambient '' {q : P | (WC m).val.val q 0 ≠ 0})
      have hv : IsCompact sv := (hKV m).1
      have hc : IsCompact sc := (hKC m).1
      apply (hv.union hc).of_isClosed_subset isClosed_closure
      apply closure_minimal _ (hv.isClosed.union hc.isClosed)
      rintro x ⟨q,hq,rfl⟩
      by_cases hvq : (WV m).val.val q 0 = 0
      · refine Or.inr (subset_closure ⟨q,?_,rfl⟩)
        intro hcq
        apply hq
        rw [hWVal m]
        simp only [Pi.add_apply,Pi.smul_apply,add_apply,
          smul_apply,hvq,hcq,smul_zero,add_zero]
      · exact Or.inl (subset_closure ⟨q,hvq,rfl⟩)
    have hConv₀ : Tendsto (fun m => eLpNorm (zero (W m).val.val - zero U) 2 μ) atTop (𝓝 0) := by
      simpa only [hW₀,hU₀] using combine_coefficient_limits μ c
        (fun m => zero (WV m).val.val) (fun m => zero (WC m).val.val) (zero UV) (zero UC)
        hWV₀ hWC₀
    have hConv₁ : Tendsto (fun m => eLpNorm (grad (W m).val.val - grad U) 2 μ) atTop (𝓝 0) := by
      simpa only [hW₁,hU₁] using combine_coefficient_limits μ c
        (fun m => grad (WV m).val.val) (fun m => grad (WC m).val.val) (grad UV) (grad UC)
        hWV₁ hWC₁
    have hMem₀ : MemLp (zero U) 2 μ := hU₀.symm ▸ hUV₀.add (hUC₀.const_smul c)
    have hMem₁ : MemLp (grad U) 2 μ := hU₁.symm ▸ hUV₁.add (hUC₁.const_smul c)
    have hMem'₀ : MemLp (zero U') 2 μ := hUU ▸ hMem₀
    have hMem'₁ : MemLp (grad U') 2 μ := hUU ▸ hMem₁
    have hConv'₀ : Tendsto (fun m => eLpNorm (zero (W m).val.val - zero U') 2 μ) atTop (𝓝 0) :=
      hUU ▸ hConv₀
    have hConv'₁ : Tendsto (fun m => eLpNorm (grad (W m).val.val - grad U') 2 μ) atTop (𝓝 0) :=
      hUU ▸ hConv₁
    obtain ⟨_,_,_,hF,hE,hEq⟩ :=
      OriginalASDScalarGreenPassesBothActualJetsToItsCutoff.the_same_cutoff_Green_identity_is_the_limit_in_both_original_core_jets
        S hTan hS A DA T (χ n) hTSmooth (hSmooth n) (hRange n) hGrad₂ hDelta₂
        hMem'₀ hMem'₁ ⟨W,hCompact,hConv'₀,hConv'₁⟩
    have hPairValue (p : P) :
        inner ℝ (zero (Δ T) p) (zero U' p) = (χ n p)^2 * pair p := by
      have hZero : zero U' p = (χ n p)^2 • zero T p := by
        change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) U' 0 p =
          (χ n p)^2 • CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 0 p
        rw [(green1372Aux% "actual_scalar_zero_coordinates") E J g DA.val U' p,
          (green1372Aux% "actual_scalar_zero_coordinates") E J g DA.val T p]
        apply PiLp.ext
        intro i
        change CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
          ((χ n p)^2 • T p 0) i.2 = _
        simp only [PiLp.smul_apply,map_smul,ad,β]
      rw [hZero,real_inner_smul_right]
    refine ⟨hF,hE,?_⟩
    exact (congrArg (fun f : P → ℝ => ∫ p, f p ∂μ) (funext hPairValue)).symm.trans hEq
  run_tac liftM (recordBoundary "SAME_BOTH_NATIVE_JET_LIMITS")
  have hFluxLim := (cartan1055% "shell_integrals_tend_to_zero") shell hShellMeas hOff (M + M)
    (ENNReal.add_ne_top.mpr ⟨hM.ne, hM.ne⟩) hShellBound
    (fun p => ‖grad T p‖) (fun p => ‖zero V p‖) hGrad₂.norm hV₂.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    Cflux |c| hCflux (abs_nonneg _) flux (fun n => (hGreen n).1) hFluxOff hFluxBound
  have hGradInt : Integrable (fun p => ‖grad T p‖^2) μ :=
    hGrad₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hEnergyLim := (cartan1055% "energy_integrals_recover_full_energy") χ
    (fun n => (hSmooth n).continuous.measurable) hRange hEv _ hGradInt (fun _ => sq_nonneg _)
  have hPairLim := signed_cutoff_integral_limit χ
    (fun n => (hSmooth n).continuous.measurable) hRange hEv pair hPair
  have hRhsLim :
      Tendsto (fun n => (∫ p, energy n p ∂μ) + 2 * ∫ p, flux n p ∂μ) atTop
        (𝓝 (∫ p, ‖grad T p‖^2 ∂μ)) := by
    simpa only [mul_zero,add_zero] using hEnergyLim.add (hFluxLim.const_mul 2)
  have hSameLim := hRhsLim.congr (fun n => (hGreen n).2.2.symm)
  exact ⟨hGreen,hFluxLim,tendsto_nhds_unique hPairLim hSameLim⟩

run_cmd recordBoundary "ACTUAL_GLOBAL_GREEN_ENERGY"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothExtendedScalarHasItsActualGlobalGreenEnergy
